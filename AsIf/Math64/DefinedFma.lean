import AsIf.Math64.Fma
import AsIf.Math64.Definedness
import AsIf.Math64.Defined.Fma

/-!
C defines every operation that `fma` of `kernels/math64/fma.h` executes, for every triple of words.
-/

namespace AsIf.Math64

namespace DefinedFma
open Definedness Fma

theorem add_odd (a b : Sterm) : asif_m64_add_odd_defined a b = true := by
  unfold asif_m64_add_odd_defined asif_m64_shift_odd_defined
  dsimp only
  generalize a.e - b.e = s
  rw [show BitVec.ult 126#64 s = decide (126 < s.toNat) from BitVec.ult_eq_decide ..]
  by_cases c : 126 < s.toNat
  · rw [decide_eq_true c]; rfl
  · rw [decide_eq_false c, Bool.cond_false, blt_iff.mpr (by omega)]; rfl

theorem zeros {m : W128} (h : m ≠ 0#128) : asif_m64_zeros_defined m = true := by
  unfold asif_m64_zeros_defined
  dsimp only
  cases c : (BitVec.setWidth 64 (m >>> 64) != 0#64)
  · rw [Bool.cond_false, bne_iff_ne]
    intro l
    apply h
    apply BitVec.eq_of_toNat_eq
    have a := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp c)
    have b := congrArg BitVec.toNat l
    have lt := m.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0#64).toNat = 0 from rfl] at a
    rw [BitVec.toNat_setWidth, show (0#64).toNat = 0 from rfl] at b
    rw [show (0#128).toNat = 0 from rfl]
    omega
  · rfl

/-- The shift of the rounding step is never by 0. -/
theorem round_even (m : W128) (e : W64) : asif_m64_round_even_defined m e = true := by
  unfold asif_m64_round_even_defined
  dsimp only
  obtain ⟨s, b, es, hs⟩ : ∃ s b : W64,
      (cond (BitVec.ult e 0x498#64) (0x4e2#64 - e, 0#64) (74#64, e - 0x498#64)) = (s, b) ∧
      0 < s.toNat := by
    rw [show BitVec.ult e 0x498#64 = decide (e.toNat < 1176) from BitVec.ult_eq_decide ..]
    by_cases c : e.toNat < 1176
    · rw [decide_eq_true c]
      refine ⟨_, _, rfl, ?_⟩
      rw [BitVec.toNat_sub, show (0x4e2#64).toNat = 1250 from rfl]
      omega
    · rw [decide_eq_false c]
      exact ⟨_, _, rfl, by decide⟩
  rw [es]
  dsimp only
  rw [show BitVec.ult 127#64 s = decide (127 < s.toNat) from BitVec.ult_eq_decide ..]
  by_cases c : 127 < s.toNat
  · rw [decide_eq_true c]; rfl
  · have : (s - 1#64).toNat < 128 := by
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
    rw [decide_eq_false c, Bool.cond_false, blt_iff.mpr (by omega), blt_iff.mpr this]
    rfl

end DefinedFma
open Definedness DefinedFma

/-- **`as_if_fma_cr` executes no undefined operation**, for every triple of words. -/
theorem as_if_fma_cr_is_defined (x y z : W64) : as_if_fma_cr_defined x y z = true := by
  unfold as_if_fma_cr_defined
  dsimp only
  have hl : (z &&& 0x7fffffffffffffff#64).toNat < 2^63 := by
    rw [mag_eq]; exact Nat.mod_lt _ (by decide)
  rw [Fma.sign_xor, Fma.sign_word]
  generalize x &&& 0x7fffffffffffffff#64 = i
  generalize y &&& 0x7fffffffffffffff#64 = j
  generalize z &&& 0x7fffffffffffffff#64 = l at hl
  generalize (decide (Widen.D.sign ≤ x.toNat) ^^ decide (Widen.D.sign ≤ y.toNat)) = s
  generalize decide (Widen.D.sign ≤ z.toNat) = t
  cases ci : BitVec.ule 0x7fefffffffffffff#64 (i - 1#64)
  case true => rfl
  cases cj : BitVec.ule 0x7fefffffffffffff#64 (j - 1#64)
  case true => rfl
  cases cl : BitVec.ule 0x7ff0000000000000#64 l
  case true => rfl
  cases c0 : (l == 0#64)
  case true => rfl
  have hi := Fma.special_word.mp ci
  have hj := Fma.special_word.mp cj
  have hl : 0 < l.toNat ∧ l.toNat < 0x7ff0000000000000 := by
    rw [show BitVec.ule 0x7ff0000000000000#64 l = decide (0x7ff0000000000000 ≤ l.toNat) from
      BitVec.ule_eq_decide .., decide_eq_false_iff_not] at cl
    have : l.toNat ≠ 0 := fun e => beq_eq_false_iff_ne.mp c0 (BitVec.eq_of_toNat_eq e)
    omega
  rw [normalize hi.1, normalize hj.1, normalize hl.1, add_odd, add_odd]
  simp only [Bool.or_self, Bool.cond_false, Bool.true_and, Bool.cond_self]
  -- The sum is below `2^127`, so the shift to the left is not by `-1`.
  obtain ⟨p1, p2, p3, p4, -⟩ := Fma.product_term (s := Fma.signBit s) hi hj
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := Fma.number_term (s := Fma.signBit t) hl
  obtain ⟨u, N, -, -, -, hm, -⟩ :=
    Fma.sum_term (s := s) (t := t) rfl rfl p1 p2 p3 p4 q1 q2 q3 q4 q5
  dsimp only at hm
  generalize cond _ (asif_m64_add_odd _ _) (asif_m64_add_odd _ _) = r at hm ⊢
  cases c : (r.m == 0#128)
  case true => rfl
  have m0 := beq_eq_false_iff_ne.mp c
  have pos : 0 < r.m.toNat := Nat.pos_of_ne_zero fun e => m0 (BitVec.eq_of_toNat_eq e)
  have lt : (asif_m64_zeros r.m - 1#64).toNat < 128 := by
    have := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr hm
    rw [BitVec.toNat_sub, (Fma.zeros_eq pos).1, show (1#64).toNat = 1 from rfl]
    omega
  rw [zeros m0, blt_iff.mpr lt, round_even]
  rfl

end AsIf.Math64
