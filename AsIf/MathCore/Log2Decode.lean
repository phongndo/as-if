import AsIf.MathCore.Log2Points
import AsIf.MathCore.Compare

/-! The logarithms take a positive input apart into an exponent and a significand. -/

namespace AsIf.Log2
open MathCore EFT.Lane Grid

/-- The exponent and the scaled word, as in the C functions. -/
def decode (x : W) : W × W :=
  cond (BitVec.ult x 0x800000#32)
    (let lz : W := ((clz x) - 8#32)
    let ux := ((127#32 <<< 23) ||| ((x <<< lz.toNat) &&& 0x7fffff#32))
    let e := ((-126#32) - lz)
    (ux, e))
    ((x, (x >>> 23) - 127#32))

/-- `x = 2^e*(1 + m/2^23)`. -/
structure Decoded (x : W) (e : Int) (m : Nat) : Prop where
  bound : m < 2^23
  low : -149 ≤ e
  high : e < 128
  valid : valid e m = true
  word : x = word e m
  value : val x*((2^(-126-e).toNat : Nat) : Int) = ((2^23+m : Nat) : Int)*((2^(e+126).toNat : Nat) : Int)
  frac : ((decode x).1 &&& 0x7fffff#32).toNat = m
  exp : (decode x).2.toInt = e

theorem val_pos {x : W} (h : x.toNat < 2^31) : val x = value F.n x.toNat := by
  have c := val_code x
  rw [Nat.mod_eq_of_lt h] at c
  have := c.2.1 h
  omega

theorem decoded {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000) :
    ∃ e m, Decoded x e m := by
  have v := val_pos (x := x) (by omega)
  by_cases n : 2^23 ≤ x.toNat
  · have d : decode x = (x, (x >>> 23) - 127#32) := by
      unfold decode
      rw [show BitVec.ult x 0x800000#32 = false by
        rw [BitVec.ult, decide_eq_false_iff_not]; simp; omega, cond_f]
    refine ⟨(x.toNat/2^23 : Nat) - 127, x.toNat % 2^23, Nat.mod_lt _ (by decide), by omega, by omega,
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold Log2.valid; rw [decide_eq_true (by omega), Bool.true_or]
    · apply BitVec.eq_of_toNat_eq
      unfold Log2.word
      rw [ite_eq_left (by omega), toNat_small (by omega)]
      omega
    · rw [v, value_fields n, show (-126 - (((x.toNat/2^23 : Nat) : Int) - 127)).toNat = 0 by omega,
        show (((x.toNat/2^23 : Nat) : Int) - 127 + 126).toNat = x.toNat/2^23 - 1 by omega,
        Nat.pow_zero, Int.natCast_one, Int.mul_one]
      exact Int.natCast_mul _ _
    · rw [d]; exact frac_eq x
    · rw [d, BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (127#32 : W).toInt = 127 from rfl]
      rw [Int.bmod_def]; split <;> omega
  · -- A subnormal input is shifted.
    have L := Nat.log2_self_le (show x.toNat ≠ 0 by omega)
    have U := Nat.lt_log2_self (n := x.toNat)
    have L22 : x.toNat.log2 ≤ 22 := by
      apply Nat.le_of_lt_succ
      exact (Nat.log2_lt (by omega)).mpr (by omega)
    have lz : (clz x - 8#32).toNat = 23 - x.toNat.log2 := by
      rw [BitVec.toNat_sub, clz_eq, show (8#32 : W).toNat = 8 from rfl]; omega
    generalize x.toNat.log2 = l at *
    have p : 2^l*2^(23-l) = 2^23 := by rw [← Nat.pow_add]; congr 1; omega
    have q : 2^(l+1)*2^(23-l) = 2^24 := by rw [← Nat.pow_add]; congr 1; omega
    have a := Nat.mul_le_mul_right (2^(23-l)) L
    have b := Nat.mul_lt_mul_of_pos_right U (Nat.pow_pos (n := 23-l) (show 0 < 2 by decide))
    rw [p] at a
    rw [q] at b
    have d : decode x = (((127#32 <<< 23) ||| ((x <<< (clz x - 8#32).toNat) &&& 0x7fffff#32)),
        (-126#32) - (clz x - 8#32)) := by
      unfold decode
      rw [show BitVec.ult x 0x800000#32 = true by
        rw [BitVec.ult, decide_eq_true_eq]; simp; omega, cond_t]
    have f : ((x <<< (clz x - 8#32).toNat) &&& 0x7fffff#32).toNat = x.toNat*2^(23-l) - 2^23 := by
      rw [frac_eq, BitVec.toNat_shiftLeft, lz, Nat.shiftLeft_eq]
      omega
    have e1 : (-126 - ((l:Int) - 149)).toNat = 23 - l := by omega
    refine ⟨(l:Int) - 149, x.toNat*2^(23-l) - 2^23, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Log2.valid
      rw [e1, show 2^23 + (x.toNat*2^(23-l) - 2^23) = x.toNat*2^(23-l) by omega, Nat.mul_mod_left]
      simp only [decide_true, Bool.or_true]
    · apply BitVec.eq_of_toNat_eq
      unfold Log2.word
      rw [ite_eq_right (by omega), e1, show 2^23 + (x.toNat*2^(23-l) - 2^23) = x.toNat*2^(23-l) by omega,
        Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), toNat_small (by omega)]
    · rw [v, value_low (by omega), e1, show 2^23 + (x.toNat*2^(23-l) - 2^23) = x.toNat*2^(23-l) by omega,
        show ((l:Int) - 149 + 126).toNat = 0 by omega, Nat.pow_zero, Int.natCast_one, Int.mul_one]
      exact (Int.natCast_mul _ _).symm
    · rw [d, frac_eq, or_eq_add (k := 23) (by rw [f]; omega) (by decide), f]
      have : (127#32 <<< 23 : W).toNat = 127*2^23 := by decide
      omega
    · have : clz x - 8#32 = BitVec.ofNat 32 (23-l) := by
        apply BitVec.eq_of_toNat_eq; rw [lz, toNat_small (by omega)]
      rw [d, this, BitVec.toInt_sub, show (-126#32 : W).toInt = -126 by decide,
        BitVec.toInt_eq_toNat_of_lt (by rw [toNat_small (by omega)]; omega), toNat_small (by omega),
        Int.bmod_def]
      split <;> omega

end AsIf.Log2
