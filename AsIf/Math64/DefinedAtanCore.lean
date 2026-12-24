import AsIf.Math64.DefinedLogRound
import AsIf.Math64.Defined.AtanCore

/-!
C defines every operation of `kernels/math64/atan_core.h`. The angle of a point needs no condition:
all indices of the tables are masked or compared with their end.
-/

namespace AsIf.Math64.Defined

theorem atan_unit_defined (q : Sdd) : asif_m64_atan_unit_defined q = true := by
  unfold asif_m64_atan_unit_defined
  dsimp only
  generalize BitVec.setWidth 32 _ &&& 255#32 = j
  have i : (cond (BitVec.ult j 128#32) j 128#32).toNat < 129 := by
    cases c : BitVec.ult j 128#32
    · exact (by decide : (128#32).toNat < 129)
    · exact Nat.lt_succ_of_lt (of_decide_eq_true c)
  simp only [blt i, Bool.and_true]

theorem atan_turn_defined (a : Sdd) (steep left : W) :
    asif_m64_atan_turn_defined a steep left = true := by
  unfold asif_m64_atan_turn_defined
  dsimp only
  generalize 2#32 * steep + left = j
  have k : (j &&& 3#32).toNat < 4 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [blt k, Bool.and_true]

/-- **`asif_m64_atan_core` executes no undefined operation**, for all arguments. -/
theorem atan_core_defined (y x : Sdd) (left : W) : asif_m64_atan_core_defined y x left = true := by
  unfold asif_m64_atan_core_defined
  simp only [atan_unit_defined, atan_turn_defined, Bool.and_true]

/-- **`asif_m64_atan_word` executes no undefined operation**, for all words. -/
theorem atan_word_defined (v : W64) : asif_m64_atan_word_defined v = true := by
  unfold asif_m64_atan_word_defined
  simp only [atan_unit_defined, atan_turn_defined, Bool.and_true]

/-- The step for tiny numbers, for every positive finite one. -/
theorem atanpi_tiny_defined {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    asif_m64_atanpi_tiny_defined u = true := by
  obtain ⟨-, -, e, -⟩ := normalize_eq h0 h
  unfold asif_m64_atanpi_tiny_defined
  simp only [(normalize_of_positive h0 h).1, Bool.true_and]
  generalize asif_m64_normalize u = n at *
  have s : (BitVec.setWidth 32 n.e).toNat = n.e.toNat := by
    rw [BitVec.toNat_setWidth]
    omega
  have i := toInt_small (a := BitVec.setWidth 32 n.e) (by omega)
  have c : (0x466#32).toInt = 1126 := rfl
  have d := toInt_sub (a := BitVec.setWidth 32 n.e) (b := 0x466#32) (by omega)
  rw [sub_iff.mpr (by omega), Bool.true_and]
  exact dd_code_defined _ (by omega) (by omega) (by decide) (by decide)

end AsIf.Math64.Defined
