import AsIf.Math64.Round
import AsIf.Math64.Wide
import AsIf.Math64.DefinedLimbs
import AsIf.Math64.Defined.Round
import AsIf.Math64.Defined.DdRound

/-!
C defines every operation of `kernels/math64/round.h` and `dd_round.h`. `asif_m64_to_fix` and
`asif_m64_mid` take all words, also infinities and NaNs. `asif_m64_nearest` needs a number of at
least `2^64`, which `interval` and `around` give for both ends of an interval around a result of
`asif_m64_to_fix`. The error bound of `dd_round.h` has 1 to 127 bits, and the magnitude of an
exponent that a caller adds is at most `2^29`.
-/

namespace AsIf.Math64.Defined

set_option exponentiation.threshold 2200

/-! ## Signed numbers of 32 bits -/

theorem add_iff {a b : W} : (!(BitVec.saddOverflow a b)) = true ↔
    -2^31 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2^31 := by
  simp [BitVec.saddOverflow]
  omega

theorem sub_iff {a b : W} : (!(BitVec.ssubOverflow a b)) = true ↔
    -2^31 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2^31 := by
  simp [BitVec.ssubOverflow]
  omega

theorem toInt_add {a b : W} (h : -2^31 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2^31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_sub {a b : W} (h : -2^31 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2^31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- A number below `2^31` is the same with a sign and without. -/
theorem toInt_small {a : W} (h : a.toNat < 2^31) : a.toInt = a.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

theorem toNat_of_toInt {a : W} (h : 0 ≤ a.toInt) : (a.toNat : Int) = a.toInt := by
  have := a.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> split <;> omega

/-! ## Conversions -/

/-- The integer part of a number whose magnitude has a code below that of `2^63`. -/
theorem fits_of_below {s : W64} (h : dlt (dabs s) 0x43e0000000000000#64 = true) :
    fitsI64 s = true := by
  have code : s.toNat % 2^63 < 0x43e0000000000000 := by
    have h : Ordered.ordLt .binary64 (dabs s).toNat 0x43e0000000000000 = true := h
    rw [dabs, mag_eq] at h
    exact (Ordered.ordLt_abs_iff .binary64 s.toNat (by decide)).mp h
  have size : (Float64.val s).natAbs < 2^63 * 2^1074 := by
    have mono := Grid.increasing Format.binary64.nt code
    have top : Grid.value Format.binary64.n 0x43e0000000000000 = 2^63 * 2^1074 := by decide +kernel
    rw [top] at mono
    have e : (Float64.val s).natAbs = Grid.value Format.binary64.n (s.toNat % 2^63) := by
      unfold Float64.val EFT.signedVal
      split <;> simp <;> rfl
    rwa [e]
  have part : (whole s).natAbs < 2^63 := by
    unfold whole
    have pos : 0 < 2^1074 := Nat.two_pow_pos _
    have cast : ((2:Int)^1074) = ((2^1074 : Nat) : Int) := by rw [Int.natCast_pow]; rfl
    rw [cast]
    generalize 2^1074 = d at *
    rw [Int.natAbs_tdiv]
    exact Nat.div_lt_of_lt_mul (by rwa [Int.natAbs_natCast, Nat.mul_comm])
  refine fitsI64_iff.mpr ⟨?_, by omega, by omega⟩
  change s.toNat % 2^63 < 0x7ff0000000000000
  omega

/-! ## `round.h` -/

theorem exponent (u : W64) : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
  have := u.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem fraction (u : W64) : (u &&& 0xfffffffffffff#64).toNat < 2^52 := by
  rw [frac_eq]
  exact Nat.mod_lt _ (by decide)

theorem with_bit {f : W64} (h : f.toNat < 2^52) :
    (f ||| 0x10000000000000#64).toNat = 2^52 + f.toNat := by
  rw [BitVec.or_comm, BitVec.toNat_or, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt h]

/-- `asif_m64_to_fix` is defined for all words. -/
theorem to_fix_defined (hi lo : W64) : asif_m64_to_fix_defined hi lo = true := by
  unfold asif_m64_to_fix_defined
  have e := exponent hi
  have lt := hi.isLt
  simp only [Bool.and_eq_true, cond_iff, sub_iff, implies_true, and_true]
  refine ⟨fits_of_below, ?_⟩
  rw [toInt_small (by omega), e, show (0x470#32).toInt = 1136 from rfl]
  omega

/-- The number that `asif_m64_to_fix` returns, for all words. -/
theorem to_fix_range (hi lo : W64) :
    2^112 ≤ (asif_m64_to_fix hi lo).v.toNat ∧ (asif_m64_to_fix hi lo).v.toNat < 2^115 ∧
    -2^13 ≤ (asif_m64_to_fix hi lo).e.toInt ∧ (asif_m64_to_fix hi lo).e.toInt ≤ 2^13 := by
  unfold asif_m64_to_fix
  extract_lets u b m s t v
  have e : (BitVec.setWidth 32 b).toNat = hi.toNat / 2^52 := exponent hi
  have lt := hi.isLt
  have mv : m.toNat = 2^52 + (hi &&& 0xfffffffffffff#64).toNat := with_bit (fraction hi)
  have f := fraction hi
  have high : (BitVec.setWidth 128 m <<< 61).toNat = m.toNat * 2^61 := by
    rw [BitVec.toNat_shiftLeft, toNat_widen, Nat.shiftLeft_eq]
    omega
  have low : (BitVec.signExtend 128 t).toInt = t.toInt :=
    BitVec.toInt_signExtend_of_le (by decide)
  have t1 := BitVec.le_toInt t
  have t2 := BitVec.toInt_lt (x := t)
  have vv : v.toNat = ((BitVec.setWidth 128 m <<< 61).toNat +
      (BitVec.signExtend 128 t).toNat) % 2^128 := BitVec.toNat_add _ _
  have small := (BitVec.signExtend 128 t).isLt
  rw [high] at vv
  rw [BitVec.toInt_eq_toNat_cond] at low
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    split at low <;> omega
  · dsimp only
    split at low <;> omega
  · have : (BitVec.setWidth 32 b - 0x470#32).toInt = hi.toNat / 2^52 - 1136 := by
      have small : (BitVec.setWidth 32 b).toInt = hi.toNat / 2^52 := by
        rw [toInt_small (by omega), e]
        rfl
      rw [toInt_sub (by rw [small, show (0x470#32).toInt = 1136 from rfl]; omega), small]
      rfl
    dsimp only
    rw [this]
    omega

theorem halves_defined {v : W128} {e : W} (hv : 2^64 ≤ v.toNat) (lo : -2^30 ≤ e.toInt)
    (hi : e.toInt ≤ 2^30) : asif_m64_halves_defined v e = true := by
  have high : (BitVec.setWidth 64 (v >>> 64)).toNat = v.toNat / 2^64 := by
    have := v.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  unfold asif_m64_halves_defined
  dsimp only
  have z := clz_code (BitVec.setWidth 64 (v >>> 64))
  generalize BitVec.setWidth 64 (v >>> 64) = w at *
  have zi : (clzll w).toInt = (clzll w).toNat := toInt_small (by omega)
  generalize clzll w = c at *
  have c128 : (128#32).toInt = 128 := rfl
  have c1021 : (1021#32).toInt = 1021 := rfl
  have c54 : (54#32).toInt = 54 := rfl
  have c0 : (0#32).toInt = 0 := rfl
  have c127 : (127#32).toInt = 127 := rfl
  have nz : (w != 0#64) = true := by
    rw [bne_iff_ne]
    rintro rfl
    have : v.toNat / 2^64 = 0 := high.symm
    omega
  have n1 : (128#32 - c).toInt = 128 - c.toNat := by rw [toInt_sub (by omega)]; omega
  generalize 128#32 - c = n at *
  have b1 : (e + n).toInt = e.toInt + n.toInt := toInt_add (by omega)
  generalize e + n = en at *
  have b2 : (en + 1021#32).toInt = en.toInt + 1021 := by rw [toInt_add (by omega)]; omega
  generalize en + 1021#32 = b at *
  have s1 : (n - 54#32).toInt = n.toInt - 54 := by rw [toInt_sub (by omega)]; omega
  generalize n - 54#32 = s at *
  have s2 : (s - b).toInt = s.toInt - b.toInt ∨ 0 ≤ b.toInt := by
    by_cases h : 0 ≤ b.toInt
    · exact .inr h
    · exact .inl (toInt_sub (by omega))
  have shift (t : W) (h : 0 ≤ t.toInt) : BitVec.slt 127#32 t = false → t.toNat < 128 := by
    intro far
    have := toNat_of_toInt h
    have : ¬ (127#32).toInt < t.toInt := by rw [← BitVec.slt_iff_toInt_lt, far]; decide
    omega
  rw [nz]
  cases neg : BitVec.slt b 0#32
  · have : ¬ b.toInt < (0#32).toInt := by rw [← BitVec.slt_iff_toInt_lt, neg]; decide
    simp only [Bool.cond_false, Bool.and_eq_true, add_iff, sub_iff, cond_iff, implies_true,
      true_and, Nat.blt_eq, and_assoc]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      shift s (by omega)⟩
  · have : b.toInt < (0#32).toInt := BitVec.slt_iff_toInt_lt.mp neg
    simp only [Bool.cond_true, Bool.and_eq_true, add_iff, sub_iff, cond_iff, implies_true,
      true_and, Nat.blt_eq, and_assoc]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, shift (s - b) (by omega)⟩

theorem nearest_defined {v : W128} {e : W} (hv : 2^64 ≤ v.toNat) (lo : -2^30 ≤ e.toInt)
    (hi : e.toInt ≤ 2^30) : asif_m64_nearest_defined v e = true := halves_defined hv lo hi

/-- `asif_m64_mid` is defined for all words, and returns a mantissa with its top bit and a small
exponent. -/
theorem mid_facts (c : W64) : asif_m64_mid_defined c = true ∧
    2^63 ≤ (asif_m64_mid c).m.toNat ∧ -2^13 ≤ (asif_m64_mid c).e.toInt ∧
    (asif_m64_mid c).e.toInt ≤ 2^13 := by
  unfold asif_m64_mid_defined asif_m64_mid
  extract_lets b f m z
  have bn : b.toNat = c.toNat/2^52 := exponent c
  have clt := c.isLt
  have flt : f.toNat < 2^52 := fraction c
  have t : (cond (b == 0#32) f (f ||| 0x10000000000000#64)).toNat < 2^53 := by
    have := with_bit flt
    cases b == 0#32 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  have mn : m.toNat = 2 * (cond (b == 0#32) f (f ||| 0x10000000000000#64)).toNat + 1 := by
    simp only [m]
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  have nz : m.toNat ≠ 0 := by omega
  have zn : z.toNat = 63 - m.toNat.log2 := clz_code m
  have lo := Nat.log2_self_le nz
  have up := Nat.lt_log2_self (n := m.toNat)
  have l64 : m.toNat.log2 < 64 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt lo m.isLt)
  have shl : 2^63 ≤ (m <<< z.toNat).toNat := by
    have fit := Nat.mul_lt_mul_of_pos_right up (Nat.two_pow_pos z.toNat)
    rw [← Nat.pow_add, show m.toNat.log2 + 1 + z.toNat = 64 by omega] at fit
    have := Nat.mul_le_mul_right (2^z.toNat) lo
    rw [← Nat.pow_add, show m.toNat.log2 + z.toNat = 63 by omega] at this
    rwa [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  have ti : 0 ≤ (cond (b == 0#32) 1#32 b).toInt ∧ (cond (b == 0#32) 1#32 b).toInt < 2^12 := by
    cases b == 0#32
    · rw [Bool.cond_false, toInt_small (by omega)]
      omega
    · rw [Bool.cond_true]
      decide
  generalize cond (b == 0#32) 1#32 b = t at *
  have zi : z.toInt = z.toNat := toInt_small (by omega)
  have c1076 : (0x434#32).toInt = 1076 := rfl
  have e1 : (t - 0x434#32).toInt = t.toInt - 1076 := by rw [toInt_sub (by omega)]; omega
  have e2 : (t - 0x434#32 - z).toInt = t.toInt - 1076 - z.toNat := by
    rw [toInt_sub (by omega)]; omega
  have ne : (m != 0#64) = true := by
    rw [bne_iff_ne]
    intro h
    rw [h] at nz
    exact nz rfl
  refine ⟨?_, shl, by dsimp only; omega, by dsimp only; omega⟩
  simp only [ne, Bool.and_eq_true, sub_iff, Nat.blt_eq, true_and, and_assoc]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem mid_defined (c : W64) : asif_m64_mid_defined c = true := (mid_facts c).1

/-! ## Two results around a number -/

/-- `asif_m64_nearest` for a number of `asif_m64_to_fix`, less and more an error `d`. -/
theorem interval {hi lo : W64} {d : W128} {e : W} (small : d.toNat < 2^114)
    (room : d.toNat + 2^64 ≤ (asif_m64_to_fix hi lo).v.toNat) (e1 : -2^30 ≤ e.toInt)
    (e2 : e.toInt ≤ 2^30) :
    asif_m64_nearest_defined ((asif_m64_to_fix hi lo).v - d) e = true ∧
    asif_m64_nearest_defined ((asif_m64_to_fix hi lo).v + d) e = true := by
  obtain ⟨v1, v2, -, -⟩ := to_fix_range hi lo
  generalize asif_m64_to_fix hi lo = f at *
  refine ⟨nearest_defined ?_ e1 e2, nearest_defined ?_ e1 e2⟩
  · rw [BitVec.toNat_sub]
    omega
  · rw [BitVec.toNat_add]
    omega

/-- The same for the exponent of that number and a power of two. -/
theorem around {hi lo : W64} {d : W128} {k : W} (small : d.toNat < 2^114)
    (room : d.toNat + 2^64 ≤ (asif_m64_to_fix hi lo).v.toNat) (k1 : -2^29 ≤ k.toInt)
    (k2 : k.toInt ≤ 2^29) : let f := asif_m64_to_fix hi lo
    (!(BitVec.saddOverflow f.e k)) = true ∧
    asif_m64_nearest_defined (f.v - d) (f.e + k) = true ∧
    asif_m64_nearest_defined (f.v + d) (f.e + k) = true := by
  intro f
  obtain ⟨-, -, e1, e2⟩ : _ ∧ _ ∧ -2^13 ≤ f.e.toInt ∧ f.e.toInt ≤ 2^13 := to_fix_range hi lo
  have e := toInt_add (a := f.e) (b := k) (by omega)
  exact ⟨add_iff.mpr (by omega), interval small room (by omega) (by omega)⟩

/-- The error `v >> bits` of `dd_round.h` and `log_round.h`. -/
theorem shifted_error (hi lo : W64) {bits : Nat} (h : 1 ≤ bits) :
    ((asif_m64_to_fix hi lo).v >>> bits).toNat < 2^114 ∧
    ((asif_m64_to_fix hi lo).v >>> bits).toNat + 2^64 ≤ (asif_m64_to_fix hi lo).v.toNat := by
  obtain ⟨v1, v2, -, -⟩ := to_fix_range hi lo
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have : (asif_m64_to_fix hi lo).v.toNat / 2^bits ≤ (asif_m64_to_fix hi lo).v.toNat / 2^1 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by decide)
  omega

/-! ## `dd_round.h` -/

theorem dd_code_defined (p : Sdd) {k bits : W} (k1 : -2^29 ≤ k.toInt) (k2 : k.toInt ≤ 2^29)
    (b1 : 1 ≤ bits.toNat) (b2 : bits.toNat < 128) : asif_m64_dd_code_defined p k bits = true := by
  unfold asif_m64_dd_code_defined
  dsimp only
  generalize asif_m64_fast_two_sum p.hi p.lo = s
  obtain ⟨small, room⟩ := shifted_error s.hi s.lo b1
  obtain ⟨a1, a2, a3⟩ := around small room k1 k2
  simp only [to_fix_defined, blt b2, a1, a2, a3, Bool.and_true]

theorem dd_near_defined (p : Sdd) {bits : W} (b1 : 1 ≤ bits.toNat) (b2 : bits.toNat < 128) :
    asif_m64_dd_near_defined p bits = true := by
  unfold asif_m64_dd_near_defined
  dsimp only
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => dd_code_defined p (by decide) (by decide) b1 b2⟩

end AsIf.Math64.Defined
