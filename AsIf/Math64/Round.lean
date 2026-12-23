import AsIf.Math64.Source.Round
import AsIf.MathCore.Word
import AsIf.Float.Dyadic

/-!
The integer rounding of `kernels/math64/round.h`. The codes of a format with one more fraction bit
count the numbers and the midpoints of binary64 in increasing order: `2*i` is the number with the
code `i`, and `2*i+1` is the midpoint after it. `asif_m64_halves` finds such a code.
-/

namespace AsIf.Math64
open Grid _root_.AsIf.Dyadic

set_option exponentiation.threshold 2200

/-! Numbers and midpoints -/

theorem value_even {n : Nat} (i : Nat) : value (2*n) (2*i) = 2 * value n i := by
  unfold value spacing
  rw [Nat.mul_div_mul_left _ _ (by decide), Nat.mul_mod_mul_left, ← Nat.mul_assoc]
  split <;> simp [Nat.mul_add]

theorem value_odd {n : Nat} (hn : 0 < n) (i : Nat) :
    value (2*n) (2*i+1) = value n i + value n (i+1) := by
  have d : (2*i+1)/(2*n) = i/n := by
    rw [← Nat.div_div_eq_div_mul, show (2*i+1)/2 = i by omega]
  have m : (2*i+1)%(2*n) = 2*(i%n) + 1 := by
    rw [Nat.mod_mul, show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega]
    omega
  rw [step hn]
  unfold value spacing
  rw [d, m]
  split <;> grind

/-! Twice the code -/

theorem clzll_eq (x : W64) : (clzll x).toNat = 63 - x.toNat.log2 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

theorem log2_eq {n k : Nat} (lo : 2^k ≤ n) (hi : n < 2^(k+1)) : n.log2 = k :=
  (Nat.log2_eq_iff (by have := Nat.pow_pos (n := k) (show 0 < 2 by decide); omega)).mpr ⟨lo, hi⟩

/-- The number of bits, as the C code computes it. -/
theorem bits_eq {v : W128} {l : Nat} (hl : 64 ≤ l) (lo : 2^l ≤ v.toNat) (hi : v.toNat < 2^(l+1)) :
    (128#32 - clzll (BitVec.setWidth 64 (v >>> 64))).toNat = l + 1 := by
  have small : l < 128 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo v.isLt)
  have high : (BitVec.setWidth 64 (v >>> 64)).toNat = v.toNat / 2^64 := by
    have := v.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have e : (v.toNat / 2^64).log2 = l - 64 := by
    apply log2_eq
    · rw [Nat.le_div_iff_mul_le (by decide), ← Nat.pow_add, show l-64+64 = l by omega]
      exact lo
    · rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add, show l-64+1+64 = l+1 by omega]
      exact hi
  have c := clzll_eq (BitVec.setWidth 64 (v >>> 64))
  rw [high, e] at c
  rw [BitVec.toNat_sub, c, show (128#32).toNat = 128 from rfl]
  omega

theorem join {b h : Nat} (hb : b ≤ 2045) (hh : h < 2^54) :
    (b*2^53 % 2^64 + h % 2^64) % 2^64 = 2^53*b + h := by
  have fit : 2^53*b + h < 2^64 := by omega
  rw [← Nat.add_mod, Nat.mul_comm b]
  exact Nat.mod_eq_of_lt fit

/-- `asif_m64_halves(v, e)` is the code `c` of the largest number or midpoint that is at most
`v*2^e`. The unit of the values is `2^-1075`, and `B - S = e + 1075`. -/
theorem halves_spec {v : W128} {e : W} (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + v.toNat.log2 < 1024) :
    ∃ B S : Nat, (B:Int) - S = e.toInt + 1075 ∧ (asif_m64_halves v e).toNat < 2^53*2047 ∧
      value (2^53) (asif_m64_halves v e).toNat * 2^S ≤ v.toNat * 2^B ∧
      v.toNat * 2^B < value (2^53) ((asif_m64_halves v e).toNat + 1) * 2^S := by
  have nz : v.toNat ≠ 0 := by have := Nat.pow_pos (n := 64) (show 0 < 2 by decide); omega
  obtain ⟨l, el⟩ : ∃ l, l = v.toNat.log2 := ⟨_, rfl⟩
  have lo : 2^l ≤ v.toNat := el ▸ Nat.log2_self_le nz
  have hi : v.toNat < 2^(l+1) := el ▸ Nat.lt_log2_self
  have big : 64 ≤ l := by
    have := Nat.lt_of_le_of_lt hv hi
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp this
    omega
  have small : l < 128 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo v.isLt)
  rw [← el] at top
  have bits := bits_eq big lo hi
  -- The two shapes of the result.
  have key : ∃ B S : Nat, (B:Int) - S = e.toInt + 1075 ∧ B ≤ 2045 ∧ l ≤ S + 53 ∧
      (B = 0 ∨ S + 53 = l) ∧
      (asif_m64_halves v e).toNat = 2^53*B + v.toNat/2^S := by
    unfold asif_m64_halves
    extract_lets n b s
    have nv : n.toNat = l+1 := bits
    have ni : n.toInt = l+1 := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), nv]; rfl
    have bi : b.toInt = e.toInt + l + 1022 := by
      simp only [b, BitVec.toInt_add, ni]
      rw [show (1021#32).toInt = 1021 from rfl]
      have := e.toInt_lt
      simp only [Int.bmod_def]
      omega
    have si : s.toInt = l - 53 := by
      simp only [s, BitVec.toInt_sub, ni]
      rw [show (54#32).toInt = 54 from rfl]
      simp only [Int.bmod_def]
      omega
    by_cases neg : e.toInt + l + 1022 < 0
    · have c : BitVec.slt b 0#32 = true := by
        rw [BitVec.slt_iff_toInt_lt, bi]; exact neg
      simp only [c, Bool.cond_true]
      have ti : (s - b).toInt = -(e.toInt + 1075) := by
        rw [BitVec.toInt_sub, si, bi]
        simp only [Int.bmod_def]
        omega
      have tn : ((s - b).toNat : Int) = -(e.toInt + 1075) := by
        rw [← ti, BitVec.toInt_eq_toNat_cond]
        split
        · rfl
        · rw [BitVec.toInt_eq_toNat_cond] at ti
          have := (s-b).isLt
          split at ti <;> omega
      refine ⟨0, (s-b).toNat, by omega, by omega, by omega, .inl rfl, ?_⟩
      by_cases far : 127 < (s-b).toNat
      · have c : BitVec.slt 127#32 (s-b) = true := by
          rw [BitVec.slt_iff_toInt_lt, ti, show (127#32).toInt = 127 from rfl]; omega
        have z : v.toNat / 2^(s-b).toNat = 0 := Nat.div_eq_of_lt
          (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [c, z, show BitVec.signExtend 64 0#32 <<< 53 = 0#64 by decide]
        simp only [Bool.cond_true, BitVec.zero_add, Nat.mul_zero, Nat.zero_add,
          BitVec.toNat_ofNat, Nat.zero_mod]
      · have c : BitVec.slt 127#32 (s-b) = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, ti,
            show (127#32).toInt = 127 from rfl]
          omega
        have small : v.toNat / 2^(s-b).toNat < 2^54 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
        rw [c, show BitVec.signExtend 64 0#32 <<< 53 = 0#64 by decide]
        simp only [Bool.cond_false, BitVec.zero_add, BitVec.toNat_setWidth,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rw [Nat.mul_zero, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
    · have c : BitVec.slt b 0#32 = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, bi]; exact neg
      simp only [c, Bool.cond_false]
      have bn : (b.toNat : Int) = e.toInt + l + 1022 := by
        rw [← bi, BitVec.toInt_eq_toNat_cond]
        split
        · rfl
        · rw [BitVec.toInt_eq_toNat_cond] at bi
          have := b.isLt
          split at bi <;> omega
      have sn : s.toNat = l - 53 := by
        have : (s.toNat : Int) = l - 53 := by
          rw [← si, BitVec.toInt_eq_toNat_cond]
          split
          · rfl
          · rw [BitVec.toInt_eq_toNat_cond] at si
            have := s.isLt
            split at si <;> omega
        omega
      refine ⟨b.toNat, s.toNat, by omega, by omega, by omega, .inr (by omega), ?_⟩
      have c : BitVec.slt 127#32 s = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, si,
          show (127#32).toInt = 127 from rfl]
        omega
      have small : v.toNat / 2^s.toNat < 2^54 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
      have ext : (BitVec.signExtend 64 b).toNat = b.toNat := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
          rw [BitVec.msb_eq_toInt, bi]; simpa using neg), BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
      rw [c]
      simp only [Bool.cond_false, BitVec.toNat_add, BitVec.toNat_shiftLeft, ext,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq]
      exact join (by omega) small
  obtain ⟨B, S, units, hB, hS, shape, eq⟩ := key
  have pos : 0 < 2^S := Nat.pow_pos (by decide)
  have less : v.toNat / 2^S < 2*2^53 := by
    rw [Nat.div_lt_iff_lt_mul pos, ← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have more : B = 0 ∨ 2^53 ≤ v.toNat / 2^S := shape.imp id fun h => by
    rw [Nat.le_div_iff_mul_le pos, ← Nat.pow_add, show 53+S = l by omega]
    exact lo
  obtain ⟨val, sp⟩ := encoding (n := 2^53) (by decide) less more
  refine ⟨B, S, units, by rw [eq]; omega, ?_, ?_⟩
  · rw [eq, val, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · rw [step (by decide), eq, val, sp, ← Nat.succ_mul, Nat.mul_right_comm]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add pos

theorem nearest_eq {v : W128} {e : W} (h : (asif_m64_halves v e).toNat < 2^53*2047) :
    (asif_m64_nearest v e).toNat = ((asif_m64_halves v e).toNat + 1)/2 := by
  unfold asif_m64_nearest
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, Nat.mod_eq_of_lt
    (by rw [show (1#64).toNat = 1 from rfl]; omega)]
  rfl

/-! The midpoint -/

/-- `asif_m64_mid(c)` is the midpoint after `c`, in units of `2^-1075`. -/
theorem mid_spec {c : W64} (hc : c.toNat < 0x7ff0000000000000) :
    ∃ z : Nat, z ≤ 63 ∧ 2^63 ≤ (asif_m64_mid c).m.toNat ∧
      (asif_m64_mid c).e.toInt = ((c.toNat/2^52 - 1 : Nat) : Int) - 1075 - z ∧
      (value (2^52) c.toNat + value (2^52) (c.toNat+1)) * 2^z =
        (asif_m64_mid c).m.toNat * 2^(c.toNat/2^52 - 1) := by
  unfold asif_m64_mid
  extract_lets b f m z
  have bn : b.toNat = c.toNat/2^52 := by
    simp only [b, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have fn : f.toNat = c.toNat % 2^52 := by
    simp only [f]
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have mn : m.toNat = 2*mant (2^52) c.toNat + 1 := by
    have o : (f ||| 0x10000000000000#64).toNat = 2^52 + f.toNat := by
      rw [BitVec.or_comm, BitVec.toNat_or, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
        ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    have t : (cond (b == 0#32) f (f ||| 0x10000000000000#64)).toNat = mant (2^52) c.toNat := by
      unfold mant
      by_cases h : c.toNat/2^52 = 0
      · have : b = 0#32 := BitVec.eq_of_toNat_eq (by rw [bn, h]; rfl)
        simp only [this, beq_self_eq_true, Bool.cond_true, h, ↓reduceIte, fn, Nat.zero_add]
      · have : (b == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          rw [h'] at bn
          exact h bn.symm
        rw [this, Bool.cond_false, o, fn, ite_eq_right h]
    have lt : mant (2^52) c.toNat < 2^53 := by unfold mant; split <;> omega
    simp only [m]
    rw [BitVec.toNat_add, BitVec.toNat_mul, t, show (2#64).toNat = 2 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  have lt : m.toNat < 2^54 := by rw [mn]; unfold mant; split <;> omega
  have nz : m.toNat ≠ 0 := by omega
  have zn : z.toNat = 63 - m.toNat.log2 := clzll_eq m
  have lo := Nat.log2_self_le nz
  have hi := Nat.lt_log2_self (n := m.toNat)
  have l53 : m.toNat.log2 < 54 :=
    (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt lo lt)
  have fit : m.toNat * 2^z.toNat < 2^64 := by
    have := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (n := z.toNat) (show 0 < 2 by decide))
    rw [← Nat.pow_add, show m.toNat.log2 + 1 + z.toNat = 64 by omega] at this
    exact this
  have shl : (m <<< z.toNat).toNat = m.toNat * 2^z.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
  refine ⟨z.toNat, by omega, ?_, ?_, ?_⟩
  · change 2^63 ≤ (m <<< z.toNat).toNat
    rw [shl]
    have := Nat.mul_le_mul_right (2^z.toNat) lo
    rwa [← Nat.pow_add, show m.toNat.log2 + z.toNat = 63 by omega] at this
  · change ((cond (b == 0#32) 1#32 b - 0x434#32) - z).toInt = _
    have t : (cond (b == 0#32) 1#32 b).toNat = c.toNat/2^52 - 1 + 1 := by
      by_cases h : c.toNat/2^52 = 0
      · have : b = 0#32 := BitVec.eq_of_toNat_eq (by rw [bn, h]; rfl)
        rw [this, h]
        rfl
      · have : (b == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          rw [h'] at bn
          exact h bn.symm
        rw [this, Bool.cond_false, bn]
        omega
    have ti : (cond (b == 0#32) 1#32 b).toInt = ((c.toNat/2^52 - 1 : Nat) : Int) + 1 := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), t]
      rfl
    have zi : z.toInt = z.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
    rw [BitVec.toInt_sub, BitVec.toInt_sub, ti, zi, show (0x434#32).toInt = 1076 from rfl]
    simp only [Int.bmod_def]
    omega
  · change _ = (m <<< z.toNat).toNat * _
    rw [shl, mn, step (by decide), fields, show spacing (2^52) c.toNat = 2^shift (2^52) c.toNat
      from rfl, show c.toNat/2^52 - 1 = shift (2^52) c.toNat from rfl]
    grind

end AsIf.Math64
