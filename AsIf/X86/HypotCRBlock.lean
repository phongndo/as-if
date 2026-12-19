import AsIf.X86.ISA.Semantics
import AsIf.Optimizations.HypotExact

/-!
End-to-end machine-code verification of `as_if_hypotf_cr_block8` (154 bytes,
AVX-512 widened binary64 correctly-rounded `hypotf` block from
`kernels/x86_64/hypot_cr.S`).

Directly decodes the exact 154-byte ELF `.text` sequence via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying the System V AMD64 ABI
   return and callee-saved register contract (`Core.Returns`).
2. Read/write/stack permission safety and exact 32-byte output memory frame.
3. For EVERY lane `i : Fin 8` and EVERY arbitrary 32-bit IEEE-754 pair
   `(x_i, y_i)` (including NaNs, ±∞, ±0, subnormals, `FLT_MAX`, and exact
   Pythagorean halfway ties): whenever bit `i` of the returned slow-path mask
   in `RAX` is `0`, the 32-bit word written to `out[i]` is BIT-FOR-BIT EQUAL
   to exact IEEE-754-2019 `hypot .binary32 qnan32 x_i y_i`!
-/

namespace AsIf.X86.HypotCRBlock

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps
open AsIf.Grid AsIf.Format AsIf.Fused AsIf.Hypot AsIf.HypotExact

/-- Exact 154-byte `.text` of `as_if_hypotf_cr_block8`. -/
def bytesCR32 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x5a, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x5a, 0x0e,
    0x62, 0xf1, 0xfd, 0x48, 0x59, 0xd0, 0x62, 0xf2, 0xf5, 0x48, 0xb8, 0xd1,
    0x62, 0xf1, 0xfd, 0x48, 0x51, 0xd2, 0x62, 0xf1, 0xfd, 0x48, 0x5a, 0xda,
    0xc5, 0xfc, 0x11, 0x1a, 0xb8, 0xfe, 0xff, 0xff, 0x0f, 0x62, 0xf2, 0xfd,
    0x48, 0x7c, 0xe0, 0x62, 0xf1, 0xed, 0x48, 0xfb, 0xdc, 0xb8, 0xff, 0xff,
    0xff, 0x1f, 0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xe0, 0x62, 0xf1, 0xe5, 0x48,
    0xdb, 0xdc, 0xb8, 0x04, 0x00, 0x00, 0x00, 0x62, 0xf2, 0xfd, 0x48, 0x7c,
    0xe0, 0x62, 0xf3, 0xe5, 0x48, 0x1e, 0xcc, 0x02, 0x48, 0xb8, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x38, 0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xe0,
    0x62, 0xf3, 0xed, 0x48, 0x1e, 0xd4, 0x01, 0x48, 0xb8, 0x00, 0x00, 0x00,
    0x00, 0xff, 0xff, 0xef, 0x47, 0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xe0, 0x62,
    0xf3, 0xed, 0x48, 0x1e, 0xdc, 0x05, 0xc5, 0xed, 0x45, 0xc9, 0xc5, 0xe5,
    0x45, 0xc9, 0xc5, 0xf8, 0x93, 0xc1, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private abbrev k1 : KReg := ⟨1, by decide⟩
private abbrev k2 : KReg := ⟨2, by decide⟩
private abbrev k3 : KReg := ⟨3, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

def opsCR32 : List Instr :=
  [ .vcvtps2pdMem z0 k0 false (addrOf rdi),
    .vcvtps2pdMem z1 k0 false (addrOf rsi),
    .vfp64 .mul z2 k0 false z0 (.reg z0),
    .vfma64 .fmadd231 z2 k0 false z1 (.reg z1),
    .vsqrt64 z2 k0 false (.reg z2),
    .vcvtpd2ps z3 k0 false (.reg z2),
    .vmovStore256 (addrOf rdx) z3,
    .movImm32 rax (BitVec.ofNat 32 0x0ffffffe),
    .vpbcast64GPR z4 k0 false rax,
    .vint64 .sub z3 k0 false z2 (.reg z4),
    .movImm32 rax (BitVec.ofNat 32 0x1fffffff),
    .vpbcast64GPR z4 k0 false rax,
    .vint64 .band z3 k0 false z3 (.reg z4),
    .movImm32 rax (BitVec.ofNat 32 4),
    .vpbcast64GPR z4 k0 false rax,
    .vpcmpu64 k1 k0 z3 (.reg z4) 2,
    .movImm64 rax (BitVec.ofNat 64 0x3810000000000000),
    .vpbcast64GPR z4 k0 false rax,
    .vpcmpu64 k2 k0 z2 (.reg z4) 1,
    .movImm64 rax (BitVec.ofNat 64 0x47efffff00000000),
    .vpbcast64GPR z4 k0 false rax,
    .vpcmpu64 k3 k0 z2 (.reg z4) 5,
    .kbinB .kor k1 k2 k1,
    .kbinB .kor k1 k3 k1,
    .kmovWToGPR rax k1,
    .vzeroupper ]

/-- Kernel-checked decoding of the exact 154-byte ELF `.text` of `as_if_hypotf_cr_block8`. -/
theorem decodeCR32 : decodeAt bytesCR32 0 = some (opsCR32, .ret) := by decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

/-! ### Bit-level IEEE-754 bridges for the widened binary64 pipeline -/

private theorem pow_f32ToF64Shift :
    2 ^ (Format.binary64.q - Format.binary32.q) = 2 ^ f32ToF64Shift :=
  congrArg (2 ^ ·) rfl

private theorem sqrt64_inf {s : QWord} (h : s.toNat = Format.binary64.inf) :
    (sqrt64 s).toNat = Format.binary64.inf := by
  have h1 : isNaN .binary64 Format.binary64.inf = false := by decide
  have h2 : Format.binary64.inf % Format.binary64.sign = Format.binary64.inf := by decide
  have h3 : Format.binary64.inf ≠ 0 := by decide
  have h4 : ¬ (Format.binary64.sign ≤ Format.binary64.inf) := by decide
  have h5 : Format.binary64.inf % 2 ^ 64 = Format.binary64.inf := by decide
  simp only [sqrt64, fsqrt, h, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, h5]

private theorem sqrt64_zero {s : QWord} (h : s.toNat = 0) :
    (sqrt64 s).toNat = 0 := by
  have h1 : isNaN .binary64 0 = false := by decide
  have h2 : 0 % Format.binary64.sign = 0 := by decide
  simp only [sqrt64, fsqrt, h, h1, h2, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]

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

private theorem f32ToF64_nan_of_nan {a : DWord} (h : Format.binary32.inf < a.toNat % Format.binary32.sign) :
    isNaN .binary64 (f32ToF64 a).toNat = true := by
  rw [f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound a)]
  unfold f32ToF64Nat isNaN
  simp only [h, ↓reduceIte]
  have hp_lo : 0 < ((a.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) := by
    have hbit := Nat.testBit_or (a.toNat % Format.binary32.sign % 0x800000) 0x400000 22
    have h22 : Nat.testBit 0x400000 22 = true := by decide
    rw [h22, Bool.or_true] at hbit
    have : (a.toNat % Format.binary32.sign % 0x800000 ||| 0x400000) / 2 ^ 22 % 2 = 1 := by
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hbit
    omega
  have hp_hi : ((a.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) < 0x800000 :=
    Nat.or_lt_two_pow (n := 23) (Nat.mod_lt _ (by decide)) (by decide)
  have hlt : Format.binary64.inf + ((a.toNat % Format.binary32.sign % 0x800000) ||| 0x400000) * 2 ^ 29 <
      Format.binary64.sign := by
    change 0x7ff0000000000000 + _ * 2 ^ 29 < 0x8000000000000000; omega
  rw [(Format.packed _ hlt).1]
  simp only [decide_eq_true_eq]
  change 0x7ff0000000000000 < 0x7ff0000000000000 + _ * 2 ^ 29
  omega

private theorem quietNaN64_isNaN {x : Nat} (hx : x < 2 ^ 64) (h : isNaN .binary64 x = true) :
    isNaN .binary64 (quietNaN qbit64 x) = true ∧ quietNaN qbit64 x < 2 ^ 64 := by
  have hlt : quietNaN qbit64 x < 2 ^ 64 :=
    Nat.or_lt_two_pow (n := 64) hx (by decide)
  refine ⟨?_, hlt⟩
  unfold isNaN at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hinf : Format.binary64.inf < x % Format.binary64.sign := h
  have hmod : (x ||| qbit64) % 2 ^ 63 = (x % 2 ^ 63) ||| qbit64 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod (x ||| qbit64) 63, Nat.and_comm, Nat.and_or_distrib_left,
      Nat.and_comm _ x, Nat.and_comm _ qbit64, Nat.and_two_pow_sub_one_eq_mod x 63,
      show qbit64 &&& (2 ^ 63 - 1) = qbit64 by decide]
  have hdiv : ((x % 2 ^ 63) ||| qbit64) / 2 ^ 52 = (x % 2 ^ 63) / 2 ^ 52 := by
    have : ((x % 2 ^ 63) ||| qbit64) >>> 52 = (x % 2 ^ 63) >>> 52 ||| (qbit64 >>> 52) :=
      Nat.shiftRight_or_distrib ..
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show qbit64 >>> 52 = 0 by decide,
      Nat.or_zero] at this
    exact this
  have hbit51 : 2 ^ 51 ≤ ((x % 2 ^ 63) ||| qbit64) % 2 ^ 52 := by
    have htest := Nat.testBit_or (x % 2 ^ 63) qbit64 51
    have hq51 : Nat.testBit qbit64 51 = true := by decide
    rw [hq51, Bool.or_true] at htest
    have h1 : ((x % 2 ^ 63) ||| qbit64) / 2 ^ 51 % 2 = 1 := by
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using htest
    have h2 := Nat.div_add_mod ((x % 2 ^ 63) ||| qbit64) (2 ^ 52)
    omega
  have he : (x % 2 ^ 63) / 2 ^ 52 = 0x7ff := by
    change 0x7ff0000000000000 < x % 2 ^ 63 at hinf
    have := Nat.mod_lt x (by decide : 0 < 2 ^ 63)
    omega
  have hre := Nat.div_add_mod ((x % 2 ^ 63) ||| qbit64) (2 ^ 52)
  change 0x7ff0000000000000 < (x ||| qbit64) % 2 ^ 63
  rw [hmod]
  omega

private theorem nan_propagates_to_r {u v : QWord}
    (h : isNaN .binary64 u.toNat = true ∨ isNaN .binary64 v.toNat = true) :
    0x47efffff00000000 ≤ (sqrt64 (fmadd64 v v (mul64 u u))).toNat := by
  have hnan_s : isNaN .binary64 (fmadd64 v v (mul64 u u)).toNat = true := by
    have hnan_p : isNaN .binary64 u.toNat = true → isNaN .binary64 (mul64 u u).toNat = true := by
      intro hu
      have hnan2 : nan2 .binary64 qbit64 qnan64 u.toNat u.toNat = quietNaN qbit64 u.toNat := by
        simp [nan2, hu]
      have hread : Fused.read .binary64 u.toNat = .nan := by
        unfold Fused.read; unfold isNaN at hu; simp only [decide_eq_true_eq] at hu; simp [hu]
      have ⟨his, hlt⟩ := quietNaN64_isNaN u.isLt hu
      simp only [mul64, fmul, hnan2, hread, Exact.mul, Fused.write, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
      exact his
    rcases h with hu | hv
    · have hp := hnan_p hu
      have hread_p : Fused.read .binary64 (mul64 u u).toNat = .nan := by
        unfold Fused.read; unfold isNaN at hp; simp only [decide_eq_true_eq] at hp; simp [hp]
      have hnan3 : isNaN .binary64 (nan3 .binary64 qbit64 qnan64 v.toNat v.toNat (mul64 u u).toNat) = true ∧
          nan3 .binary64 qbit64 qnan64 v.toNat v.toNat (mul64 u u).toNat < 2 ^ 64 := by
        unfold nan3
        by_cases hvv : isNaN .binary64 v.toNat = true
        · simp only [hvv, ↓reduceIte]; exact quietNaN64_isNaN v.isLt hvv
        · simp only [hvv, ↓reduceIte, hp]; exact quietNaN64_isNaN (mul64 u u).isLt hp
      have hexact : ((Fused.read .binary64 v.toNat).mul (Fused.read .binary64 v.toNat)).add .nearest
          ((Fused.read .binary64 (mul64 u u).toNat).scale Format.binary64.q) = .nan := by
        rw [hread_p]; cases (Fused.read .binary64 v.toNat).mul (Fused.read .binary64 v.toNat) <;> rfl
      simp only [fmadd64, FloatOps.fma, Bool.false_eq_true, ↓reduceIte, Fused.fma, hexact,
        Fused.write, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnan3.2]
      exact hnan3.1
    · have hnan3 : nan3 .binary64 qbit64 qnan64 v.toNat v.toNat (mul64 u u).toNat = quietNaN qbit64 v.toNat := by
        simp [nan3, hv]
      have hread_v : Fused.read .binary64 v.toNat = .nan := by
        unfold Fused.read; unfold isNaN at hv; simp only [decide_eq_true_eq] at hv; simp [hv]
      have ⟨his, hlt⟩ := quietNaN64_isNaN v.isLt hv
      simp only [fmadd64, FloatOps.fma, hnan3, Bool.false_eq_true, ↓reduceIte, Fused.fma, hread_v,
        Exact.mul, Exact.add, Fused.write, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact his
  have ⟨his_r, hlt_r⟩ := quietNaN64_isNaN (fmadd64 v v (mul64 u u)).isLt hnan_s
  have hr_eq : (sqrt64 (fmadd64 v v (mul64 u u))).toNat = quietNaN qbit64 (fmadd64 v v (mul64 u u)).toNat := by
    simp only [sqrt64, fsqrt, hnan_s, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_r]
  rw [hr_eq]
  unfold isNaN at his_r
  simp only [decide_eq_true_eq] at his_r
  have := Nat.mod_le (quietNaN qbit64 (fmadd64 v v (mul64 u u)).toNat) Format.binary64.sign
  change 0x7ff0000000000000 < _ at his_r
  omega

private theorem sq_nonneg_exact (x : QWord) (hnotnan : isNaN .binary64 x.toNat = false) :
    (∃ v : Nat, (Fused.read .binary64 x.toNat).mul (Fused.read .binary64 x.toNat) = .finite (↑v) false) ∨
    (Fused.read .binary64 x.toNat).mul (Fused.read .binary64 x.toNat) = .infinity false := by
  unfold Fused.read
  unfold isNaN at hnotnan; simp only [decide_eq_false_iff_not] at hnotnan
  simp only [hnotnan, ↓reduceIte]
  split
  · right; simp [Exact.mul]
  · left
    refine ⟨value Format.binary64.n (x.toNat % Format.binary64.sign) *
            value Format.binary64.n (x.toNat % Format.binary64.sign), ?_⟩
    simp only [Exact.mul]
    split
    · simp [Int.neg_mul_neg]
    · simp

private theorem inf_propagates_to_r {u v : QWord}
    (hu_nn : isNaN .binary64 u.toNat = false) (hv_nn : isNaN .binary64 v.toNat = false)
    (hinf : u.toNat % Format.binary64.sign = Format.binary64.inf ∨
            v.toNat % Format.binary64.sign = Format.binary64.inf) :
    0x47efffff00000000 ≤ (sqrt64 (fmadd64 v v (mul64 u u))).toNat := by
  have hp_nonneg : Fused.read .binary64 (mul64 u u).toNat = .infinity false ∨
      ∃ w : Nat, Fused.read .binary64 (mul64 u u).toNat = .finite (↑w) false := by
    rcases sq_nonneg_exact u hu_nn with ⟨w, hw⟩ | hw
    · have hmul : (mul64 u u).toNat = round .binary64 (2 ^ Format.binary64.q) w := by
        have hneg : negative (↑w : Int) false = false := by simp [negative]
        have hle := (round_correct .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide)) w).1
        have hbd : round .binary64 (2 ^ Format.binary64.q) w < 2 ^ 64 :=
          pack64_bound false (Nat.lt_of_le_of_lt hle Format.binary64.room)
        simp only [mul64, fmul, hw, Fused.write, hneg, Fused.magnitude,
          Int.natAbs_natCast, Format.pack, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbd]
      rw [hmul]
      have hle := (round_correct .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide)) w).1
      have hlt : round .binary64 (2 ^ Format.binary64.q) w < Format.binary64.sign :=
        Nat.lt_of_le_of_lt hle Format.binary64.room
      unfold Fused.read
      rw [Nat.mod_eq_of_lt hlt, decide_eq_false (Nat.not_le.mpr hlt), ite_eq_right (Nat.not_lt.mpr hle)]
      split
      · left; rfl
      · right; exact ⟨_, rfl⟩
    · have hmul : (mul64 u u).toNat = Format.binary64.inf := by
        simp only [mul64, fmul, hw, Fused.write, Format.pack, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat, show Format.binary64.inf % 2 ^ 64 = Format.binary64.inf by decide]
      rw [hmul]
      left; decide
  have hs_inf : (fmadd64 v v (mul64 u u)).toNat = Format.binary64.inf := by
    have hsum_inf : ((Fused.read .binary64 v.toNat).mul (Fused.read .binary64 v.toNat)).add .nearest
        ((Fused.read .binary64 (mul64 u u).toNat).scale Format.binary64.q) = .infinity false := by
      rcases hinf with hui | hvi
      · have hu_read : Fused.read .binary64 u.toNat = .infinity (decide (Format.binary64.sign ≤ u.toNat)) := by
          unfold Fused.read; rw [hui]; simp
        have hmul_inf : (mul64 u u).toNat = Format.binary64.inf := by
          simp only [mul64, fmul, hu_read, Exact.mul, Bool.xor_self, Fused.write,
            Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            show Format.binary64.inf % 2 ^ 64 = Format.binary64.inf by decide]
        have hp_read : Fused.read .binary64 (mul64 u u).toNat = .infinity false := by
          rw [hmul_inf]; decide
        rw [hp_read]
        rcases sq_nonneg_exact v hv_nn with ⟨w, hw⟩ | hw <;> simp [hw, Exact.scale, Exact.add]
      · have hv_read : Fused.read .binary64 v.toNat = .infinity (decide (Format.binary64.sign ≤ v.toNat)) := by
          unfold Fused.read; rw [hvi]; simp
        have hv2 : (Fused.read .binary64 v.toNat).mul (Fused.read .binary64 v.toNat) = .infinity false := by
          simp [hv_read, Exact.mul]
        rw [hv2]
        rcases hp_nonneg with hp | ⟨w, hp⟩ <;> simp [hp, Exact.scale, Exact.add]
    simp only [fmadd64, FloatOps.fma, Bool.false_eq_true, ↓reduceIte, Fused.fma, hsum_inf,
      Fused.write, Format.pack, BitVec.toNat_ofNat,
      show Format.binary64.inf % 2 ^ 64 = Format.binary64.inf by decide]
  have hr_inf : (sqrt64 (fmadd64 v v (mul64 u u))).toNat = Format.binary64.inf :=
    sqrt64_inf hs_inf
  rw [hr_inf]; decide

/-- Helper 1: If `r < 0x47efffff00000000`, both binary32 inputs are strictly finite. -/
private theorem cr_inputs_finite (xi yi : DWord)
    (hr_hi : (sqrt64 (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)))).toNat <
      0x47efffff00000000) :
    xi.toNat % Format.binary32.sign < Format.binary32.inf ∧
    yi.toNat % Format.binary32.sign < Format.binary32.inf := by
  let u := f32ToF64 xi
  let v := f32ToF64 yi
  have hxi_nn : isNaN .binary32 xi.toNat = false := by
    by_cases hn : Format.binary32.inf < xi.toNat % Format.binary32.sign
    · exact absurd hr_hi (Nat.not_lt_of_le (nan_propagates_to_r (u := u) (v := v) (Or.inl (f32ToF64_nan_of_nan hn))))
    · simp [isNaN, hn]
  have hyi_nn : isNaN .binary32 yi.toNat = false := by
    by_cases hn : Format.binary32.inf < yi.toNat % Format.binary32.sign
    · exact absurd hr_hi (Nat.not_lt_of_le (nan_propagates_to_r (u := u) (v := v) (Or.inr (f32ToF64_nan_of_nan hn))))
    · simp [isNaN, hn]
  have hu_nn : isNaN .binary64 u.toNat = false := by
    by_cases hn : isNaN .binary64 u.toNat = true
    · exact absurd hr_hi (Nat.not_lt_of_le (nan_propagates_to_r (u := u) (v := v) (Or.inl hn)))
    · exact Bool.eq_false_iff.mpr hn
  have hv_nn : isNaN .binary64 v.toNat = false := by
    by_cases hn : isNaN .binary64 v.toNat = true
    · exact absurd hr_hi (Nat.not_lt_of_le (nan_propagates_to_r (u := u) (v := v) (Or.inr hn)))
    · exact Bool.eq_false_iff.mpr hn
  refine ⟨?_, ?_⟩
  · have hle : xi.toNat % Format.binary32.sign ≤ Format.binary32.inf := by
      unfold isNaN at hxi_nn; simp only [decide_eq_false_iff_not] at hxi_nn; omega
    by_cases heq : xi.toNat % Format.binary32.sign = Format.binary32.inf
    · exfalso
      have hu_inf : u.toNat % Format.binary64.sign = Format.binary64.inf := by
        rw [show u = f32ToF64 xi from rfl, f32ToF64, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (f32ToF64_bound xi)]
        unfold f32ToF64Nat; simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        exact (Format.packed _ Format.binary64.room).1
      exact Nat.not_lt_of_le (inf_propagates_to_r hu_nn hv_nn (Or.inl hu_inf)) hr_hi
    · exact Nat.lt_of_le_of_ne hle heq
  · have hle : yi.toNat % Format.binary32.sign ≤ Format.binary32.inf := by
      unfold isNaN at hyi_nn; simp only [decide_eq_false_iff_not] at hyi_nn; omega
    by_cases heq : yi.toNat % Format.binary32.sign = Format.binary32.inf
    · exfalso
      have hv_inf : v.toNat % Format.binary64.sign = Format.binary64.inf := by
        rw [show v = f32ToF64 yi from rfl, f32ToF64, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (f32ToF64_bound yi)]
        unfold f32ToF64Nat; simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        exact (Format.packed _ Format.binary64.room).1
      exact Nat.not_lt_of_le (inf_propagates_to_r hu_nn hv_nn (Or.inr hv_inf)) hr_hi
    · exact Nat.lt_of_le_of_ne hle heq

/-- Helper 2: Exact squared widened binary64 representation for any finite binary32 word. -/
private theorem cr_widened_sq_exact {a : DWord}
    (ha : a.toNat % Format.binary32.sign < Format.binary32.inf) :
    (Fused.read .binary64 (f32ToF64 a).toNat).mul (Fused.read .binary64 (f32ToF64 a).toNat) =
      .finite (↑((value Format.binary32.n (a.toNat % Format.binary32.sign) * 2 ^ f32ToF64Shift) ^ 2 : Nat) : Int) false := by
  obtain ⟨u64, hu64_fin, hu64_rd, hu64_val⟩ := widen_f32_exact ha
  have hu_mag : (f32ToF64 a).toNat % Format.binary64.sign = u64 := by
    rw [f32ToF64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (f32ToF64_bound a)]
    unfold f32ToF64Nat
    simp only [Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.ne_of_lt ha, ↓reduceIte]
    split
    · rename_i h0
      have hu0 : u64 = 0 := by
        have hz : 1 * value Format.binary64.n 0 = 0 := by simp [value]
        rw [← hu64_rd, h0, show value Format.binary32.n 0 = 0 by simp [value], Nat.zero_mul, ← hz]
        exact round_exact .binary64 (d := 1) (by decide) (Nat.zero_le _)
      rw [hu0]; exact (Format.packed _ (by decide)).1
    · rw [pow_f32ToF64Shift, hu64_rd]
      exact (Format.packed _ (Nat.lt_trans hu64_fin Format.binary64.room)).1
  unfold Fused.read
  rw [hu_mag, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hu64_fin)),
    ite_eq_right (Nat.ne_of_lt hu64_fin), hu64_val]
  simp only [Exact.mul]
  split <;> simp [Int.neg_mul_neg, ← Int.natCast_mul, ← Nat.pow_two]

private theorem mul64_nonneg_eq (u : QWord) {A pVal : Nat}
    (hu2 : (Fused.read .binary64 u.toNat).mul (Fused.read .binary64 u.toNat) = .finite (↑A : Int) false)
    (hp_rd : round .binary64 (2 ^ Format.binary64.q) A = pVal)
    (hp_fin : pVal < Format.binary64.inf) :
    (mul64 u u).toNat = pVal := by
  have hneg_nat : negative (↑A : Int) false = false := by simp [negative]
  have hp_lt : pVal < 2 ^ 64 := Nat.lt_trans hp_fin (by decide : Format.binary64.inf < 2 ^ 64)
  simp only [mul64, fmul, hu2, Fused.write, hneg_nat, Fused.magnitude,
    Int.natAbs_natCast, hp_rd, Format.pack, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt]

private theorem f64ToF32_pos_fin (r : QWord) (hpos : 0 < r.toNat) (hfin : r.toNat < Format.binary64.inf) :
    (f64ToF32 r).toNat = round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r.toNat) := by
  have hr_lt_s : r.toNat < Format.binary64.sign := Nat.lt_trans hfin Format.binary64.room
  have hres_le := (round_correct .binary32 (d := 2 ^ f32ToF64Shift) (Nat.pow_pos (by decide)) (value Format.binary64.n r.toNat)).1
  have hres_lt : round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r.toNat) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hres_le (by decide : Format.binary32.inf < 2 ^ 32)
  simp only [f64ToF32, f64ToF32Nat, Nat.mod_eq_of_lt hr_lt_s,
    decide_eq_false (Nat.not_le.mpr hr_lt_s),
    Nat.not_lt.mpr (Nat.le_of_lt hfin), Nat.ne_of_lt hfin, Nat.ne_of_gt hpos, ↓reduceIte,
    Format.pack, Bool.false_eq_true, BitVec.toNat_ofNat, pow_f32ToF64Shift]
  exact Nat.mod_eq_of_lt hres_lt

private theorem fma64_nonneg_eq (v p64 : QWord) {A B pVal : Nat}
    (hv2 : (Fused.read .binary64 v.toNat).mul (Fused.read .binary64 v.toNat) = .finite (↑B : Int) false)
    (hp_read : Fused.read .binary64 p64.toNat = .finite (↑pVal : Int) false)
    (hsum : B + pVal * 2 ^ Format.binary64.q = A) :
    (fmadd64 v v p64).toNat = round .binary64 (2 ^ Format.binary64.q) A := by
  have hneg_nat : ∀ w : Nat, negative (↑w : Int) false = false := fun _ => by simp [negative]
  have hs_le := (round_correct .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide)) A).1
  have hs_lt : round .binary64 (2 ^ Format.binary64.q) A < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hs_le (by decide : Format.binary64.inf < 2 ^ 64)
  simp only [fmadd64, FloatOps.fma, Bool.false_eq_true, ↓reduceIte, Fused.fma,
    hv2, hp_read, Exact.scale, Exact.add,
    show (Mode.nearest = Mode.downward) = False by decide,
    ← Int.natCast_mul, ← Int.natCast_add, hsum, hneg_nat, Bool.and_self,
    Fused.write, Fused.magnitude, Int.natAbs_natCast, Format.pack,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]

private theorem sqrt64_pos_fin (s64 : QWord)
    (hpos : 0 < s64.toNat) (hfin : s64.toNat < Format.binary64.inf) :
    (sqrt64 s64).toNat = root Format.binary64.n Format.binary64.q s64.toNat Format.binary64.last := by
  have hs_lt_s : s64.toNat < Format.binary64.sign := Nat.lt_trans hfin Format.binary64.room
  have hroot_le := (root_correct Format.binary64.precision (Nat.le_sub_one_of_lt hfin) Format.binary64.one).1
  have hroot_lt : root Format.binary64.n Format.binary64.q s64.toNat Format.binary64.last < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hroot_le (by decide : Format.binary64.last < 2 ^ 64)
  simp only [sqrt64, fsqrt, isNaN, Nat.mod_eq_of_lt hs_lt_s,
    decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hfin)), Bool.false_eq_true, ↓reduceIte,
    Nat.ne_of_gt hpos, Nat.not_le.mpr hs_lt_s, Nat.ne_of_lt hfin,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hroot_lt]

/-- Helper 3: `fmadd64(v, v, mul64(u, u))` rounds `(X² + Y²) * (2^925)²` with a single binary64 rounding! -/
private theorem cr_fma_eq {xi yi : DWord}
    (hxi_fin : xi.toNat % Format.binary32.sign < Format.binary32.inf)
    (hyi_fin : yi.toNat % Format.binary32.sign < Format.binary32.inf) :
    (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi))).toNat =
      round .binary64 (2 ^ Format.binary64.q)
        ((value Format.binary32.n (xi.toNat % Format.binary32.sign) ^ 2 +
          value Format.binary32.n (yi.toNat % Format.binary32.sign) ^ 2) * (2 ^ f32ToF64Shift) ^ 2) := by
  have hu2 := cr_widened_sq_exact hxi_fin
  have hv2 := cr_widened_sq_exact hyi_fin
  obtain ⟨pVal, hpVal_fin, hpVal_rd, hpVal_eq⟩ := widen_f32_sq_exact hxi_fin
  have hp64_eq : (mul64 (f32ToF64 xi) (f32ToF64 xi)).toNat = pVal :=
    mul64_nonneg_eq (f32ToF64 xi) hu2 hpVal_rd hpVal_fin
  have hp_read : Fused.read .binary64 (mul64 (f32ToF64 xi) (f32ToF64 xi)).toNat =
      .finite (↑(value Format.binary64.n pVal : Nat) : Int) false := by
    rw [hp64_eq]; unfold Fused.read
    have hlt : pVal < Format.binary64.sign := Nat.lt_trans hpVal_fin Format.binary64.room
    rw [Nat.mod_eq_of_lt hlt, decide_eq_false (Nat.not_le.mpr hlt),
      ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hpVal_fin)), ite_eq_right (Nat.ne_of_lt hpVal_fin)]
    simp
  have hsum : (value Format.binary32.n (yi.toNat % Format.binary32.sign) * 2 ^ f32ToF64Shift) ^ 2 +
      value Format.binary64.n pVal * 2 ^ Format.binary64.q =
      (value Format.binary32.n (xi.toNat % Format.binary32.sign) ^ 2 +
       value Format.binary32.n (yi.toNat % Format.binary32.sign) ^ 2) * (2 ^ f32ToF64Shift) ^ 2 := by
    rw [hpVal_eq, Nat.mul_pow, Nat.mul_pow, Nat.add_comm, ← Nat.add_mul]
  exact fma64_nonneg_eq (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)) hv2 hp_read hsum

/-- Per-lane soundness lemma: if the three unsigned guard checks pass on
`r = sqrt64(fmadd64(v, v, mul64(u, u)))`, then `f64ToF32 r` is bit-for-bit
equal to IEEE-754 `hypot .binary32 qnan32 xi yi` for ALL 2⁶⁴ input pairs `(xi, yi)`! -/
private theorem cr_lane_exact (xi yi : DWord)
    (hr_lo : 0x3810000000000000 ≤
      (sqrt64 (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)))).toNat)
    (hr_hi : (sqrt64 (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)))).toNat <
      0x47efffff00000000)
    (hr_guard : 4 <
      ((sqrt64 (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)))).toNat - 0x0ffffffe) %
        2 ^ 29) :
    (f64ToF32 (sqrt64 (fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi))))).toNat =
      hypot .binary32 qnan32 xi.toNat yi.toNat := by
  have ⟨hxi_fin, hyi_fin⟩ := cr_inputs_finite xi yi hr_hi
  have hs64_eq := cr_fma_eq hxi_fin hyi_fin
  generalize hs_def : fmadd64 (f32ToF64 yi) (f32ToF64 yi) (mul64 (f32ToF64 xi) (f32ToF64 xi)) = s64 at hr_lo hr_hi hr_guard hs64_eq ⊢
  generalize hr_def : sqrt64 s64 = r at hr_lo hr_hi hr_guard ⊢
  have hs64_le_inf : s64.toNat ≤ Format.binary64.inf := by
    rw [hs64_eq]; exact (round_correct .binary64 (d := 2 ^ Format.binary64.q) (Nat.pow_pos (by decide)) _).1
  have hs64_fin : s64.toNat < Format.binary64.inf := by
    by_cases heq : s64.toNat = Format.binary64.inf
    · exfalso
      have hr_inf : r.toNat = Format.binary64.inf := hr_def ▸ sqrt64_inf heq
      have : Format.binary64.inf = 0x7ff0000000000000 := rfl
      omega
    · exact Nat.lt_of_le_of_ne hs64_le_inf heq
  have hs64_pos : 0 < s64.toNat := by
    by_cases h0 : s64.toNat = 0
    · exfalso
      have hr_zero : r.toNat = 0 := hr_def ▸ sqrt64_zero h0
      omega
    · exact Nat.pos_of_ne_zero h0
  have hr_root : r.toNat = root Format.binary64.n Format.binary64.q s64.toNat Format.binary64.last :=
    hr_def ▸ sqrt64_pos_fin s64 hs64_pos hs64_fin
  have hcore := widen_cr_f32_core hs64_eq hs64_fin hr_root hr_lo hr_hi hr_guard
  have hout_eq : (f64ToF32 r).toNat = round .binary32 (2 ^ f32ToF64Shift) (value Format.binary64.n r.toNat) :=
    f64ToF32_pos_fin r (Nat.lt_of_lt_of_le (by decide) hr_lo) (Nat.lt_trans hr_hi (by decide))
  have hhyp_eq : hypot .binary32 qnan32 xi.toNat yi.toNat =
      mag .binary32 (value Format.binary32.n (xi.toNat % Format.binary32.sign) ^ 2 +
        value Format.binary32.n (yi.toNat % Format.binary32.sign) ^ 2) := by
    unfold hypot
    simp only [Nat.ne_of_lt hxi_fin, Nat.ne_of_lt hyi_fin,
      Nat.not_lt.mpr (Nat.le_of_lt hxi_fin), Nat.not_lt.mpr (Nat.le_of_lt hyi_fin),
      or_self, ↓reduceIte]
  rw [hout_eq, hhyp_eq, hcore]

/-! ### Main Machine-Code Verification Theorem (`as_if_hypotf_cr_block8`) -/

private theorem eval_opsCR32_summary (s : Machine) :
    let e := eval s opsCR32
    let x : Fin 8 → DWord := fun i => readD s.mem ((s.reg rdi).toNat + 4 * i.val)
    let y : Fin 8 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let r : Fin 8 → QWord := fun i =>
      sqrt64 (fmadd64 (f32ToF64 (y i)) (f32ToF64 (y i)) (mul64 (f32ToF64 (x i)) (f32ToF64 (x i))))
    let outZ : ZVal := fun i => if h : i.val < 8 then f64ToF32 (r ⟨i.val, h⟩) else 0
    let k1v := buildMask8 fun i =>
      ucmp 2 (((r i - BitVec.ofNat 64 0x0ffffffe) &&& BitVec.ofNat 64 0x1fffffff)).toNat 4
    let k2v := buildMask8 fun i => ucmp 1 (r i).toNat 0x3810000000000000
    let k3v := buildMask8 fun i => ucmp 5 (r i).toNat 0x47efffff00000000
    let slow := maskBin .kor 8 k3v (maskBin .kor 8 k2v k1v)
    (∀ reg : Reg, reg ≠ rax → e.reg reg = s.reg reg) ∧
    e.reg rax = (slow &&& BitVec.ofNat 64 0xffff) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeYMM s.mem (s.reg rdx).toNat outZ := by
  dsimp only
  simp [opsCR32, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask64, maskActive,
    ZVal.broadcast64, ZVal.toQWord_ofQWord, fpBin64, fma64Lane, intVec64,
    k0, k1, k2, k3, z0, z1, z2, z3, z4, rdi, rsi, rdx, rax]
  intro reg hne
  simp [hne]

/-- **End-to-End Machine-Code Verification of `as_if_hypotf_cr_block8` (154 B ELF `.text`)**:
From the exact assembled AVX-512 ELF bytes, proves:
1. Unique terminating decoded execution (`ISA.Run`) obeying System V AMD64 ABI (`Core.Returns`).
2. Read/write/stack permission safety and exact 32-byte memory frame on `out[0..7]`.
3. For EVERY lane `i < 8` and EVERY 32-bit float pair `(x_i, y_i)`:
   if bit `i` of the returned slow-path mask `RAX` is `0`, then the 32-bit float stored at
   `out + 4*i` is BIT-EXACT IEEE-754 `hypot .binary32 qnan32 x_i y_i`! -/
theorem cr_block8_correct {p : Permissions} {s : Machine}
    (hpx : ∀ i : Fin 8, p.read ((s.reg rdi).toNat + 4 * i.val) 4)
    (hpy : ∀ i : Fin 8, p.read ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpout : ∀ i : Fin 8, p.write ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdx).toNat + 32 ≤ (s.reg rsp).toNat ∨ (s.reg rsp).toNat + 8 ≤ (s.reg rdx).toNat) :
    ∃ t, ISA.Run p bytesCR32 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdx).toNat ≤ a ∧ a < (s.reg rdx).toNat + 32) → t.mem a = s.mem a) ∧
      (t.reg rax).toNat < 256 ∧
      ∀ i : Fin 8,
        (t.reg rax).getLsbD i.val = false →
        let xi := readD s.mem ((s.reg rdi).toNat + 4 * i.val)
        let yi := readD s.mem ((s.reg rsi).toNat + 4 * i.val)
        (readD t.mem ((s.reg rdx).toNat + 4 * i.val)).toNat =
          hypot .binary32 qnan32 xi.toNat yi.toNat := by
  have hsafe : Safe p s opsCR32 := by
    simp only [opsCR32, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hpx i, fun i _ => hpy i, trivial, trivial, trivial, trivial, hpout,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have ⟨hreg, hrax, hmxcsr, hmem⟩ := eval_opsCR32_summary s
  have hrsp : (eval s opsCR32).reg rsp = s.reg rsp := hreg rsp (by decide)
  have hstk' : p.stack ((eval s opsCR32).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s opsCR32 with toCore := (eval s opsCR32).toCore.ret },
    ISA.Run.ret decodeCR32 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · -- System V AMD64 ABI return contract (`Core.Returns`)
    have hmem_stk : readLE (eval s opsCR32).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeYMM_disjoint hdisj]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx (by decide)]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp (by decide)]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12 (by decide)]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13 (by decide)]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14 (by decide)]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15 (by decide)]
  · -- Exact 32-byte memory frame preservation
    intro a hna
    change (eval s opsCR32).mem a = s.mem a
    rw [hmem, writeYMM_ne (by omega)]
  · -- `RAX < 256` (8-bit slow-path mask)
    dsimp only [Core.ret, Core.write]
    rw [ite_eq_right (by decide : rax ≠ rsp), hrax]
    unfold maskBin
    have hlt1 : (BitVec.ofNat 64 (2 ^ 8 - 1)).toNat = 255 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_and, hlt1]
    have h1 : ∀ a : Nat, (a &&& 255) < 256 := fun a => by
      rw [show 255 = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    exact Nat.lt_of_le_of_lt Nat.and_le_left (h1 _)
  · -- Per-lane bit-exact IEEE-754 correctness!
    intro i hfast
    dsimp only [Core.ret, Core.write] at hfast ⊢
    rw [ite_eq_right (by decide : rax ≠ rsp), hrax] at hfast
    change (readD (eval s opsCR32).mem ((s.reg rdx).toNat + 4 * i.val)).toNat = _
    rw [hmem, readD_writeYMM]
    simp only [show i.val < 8 from i.isLt, ↓reduceDIte]
    have hmask1 : (BitVec.ofNat 64 0xffff).getLsbD i.val = true := by
      have hi := i.isLt
      simp only [BitVec.getLsbD_ofNat, show i.val < 64 by omega, decide_true, Bool.true_and]
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
             i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hmask8 : (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i.val = true := by
      have hi := i.isLt
      simp only [BitVec.getLsbD_ofNat, show i.val < 64 by omega, decide_true, Bool.true_and]
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
             i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    simp only [maskBin, BitVec.getLsbD_and, BitVec.getLsbD_or, hmask1, hmask8,
      Bool.and_true, buildMask8_bit, Bool.or_eq_false_iff] at hfast
    obtain ⟨h3, h2, h1⟩ := hfast
    let rv := sqrt64 (fmadd64
      (f32ToF64 (readD s.mem ((s.reg rsi).toNat + 4 * i.val)))
      (f32ToF64 (readD s.mem ((s.reg rsi).toNat + 4 * i.val)))
      (mul64 (f32ToF64 (readD s.mem ((s.reg rdi).toNat + 4 * i.val)))
             (f32ToF64 (readD s.mem ((s.reg rdi).toNat + 4 * i.val)))))
    have hr_lo : 0x3810000000000000 ≤ rv.toNat := by
      unfold ucmp at h2; simp only [show 1 % 8 = 1 from rfl, decide_eq_false_iff_not] at h2
      exact Nat.le_of_not_gt h2
    have hr_hi : rv.toNat < 0x47efffff00000000 := by
      unfold ucmp at h3; simp only [show 5 % 8 = 5 from rfl, decide_eq_false_iff_not] at h3
      exact Nat.lt_of_not_ge h3
    have hr_guard : 4 < (rv.toNat - 0x0ffffffe) % 2 ^ 29 := by
      unfold ucmp at h1; simp only [show 2 % 8 = 2 from rfl, decide_eq_false_iff_not] at h1
      have hsub : ((rv - BitVec.ofNat 64 0x0ffffffe) &&& BitVec.ofNat 64 0x1fffffff).toNat =
          (rv.toNat - 0x0ffffffe) % 2 ^ 29 := by
        rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show 0x0ffffffe % 2 ^ 64 = 0x0ffffffe by decide,
          show 0x1fffffff % 2 ^ 64 = 2 ^ 29 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
        have hlt := rv.isLt
        have : (2 ^ 64 - 0x0ffffffe + rv.toNat) % 2 ^ 64 = rv.toNat - 0x0ffffffe := by omega
        rw [this]
      change ¬ ((rv - BitVec.ofNat 64 0x0ffffffe) &&& BitVec.ofNat 64 0x1fffffff).toNat ≤ 4 at h1
      rw [hsub] at h1
      omega
    exact cr_lane_exact _ _ hr_lo hr_hi hr_guard

end AsIf.X86.HypotCRBlock
