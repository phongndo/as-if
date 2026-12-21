import AsIf.Float.Nearest
import AsIf.Optimizations.RootReduction

/-!
Binary32 normalization by a rounded reciprocal and a separately rounded
product. The observable is the result word. For positive finite inputs,
the denominator may range from +0 to +∞, including subnormals. Neither
operation can produce a NaN on this domain.
-/

namespace AsIf.Optimizations.ReciprocalGap
open Format Grid IEEE754

local notation "recip" => fdiv binary32 RMode.rn 0 0x3f800000

def applyScale (x d : Nat) : Nat := fmul binary32 .rn 0 x (recip d)

private theorem recip_bound {d : Nat} (hd : d ≤ binary32.inf) :
    recip d ≤ binary32.inf := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · decide +kernel
  rcases Nat.eq_or_lt_of_le hd with rfl | fin
  · decide +kernel
  rw [fdiv_nonneg_rn binary32 0 (by decide +kernel) fin (by decide +kernel) pos]
  exact (round_correct _ (Division.positive binary32.nt pos) _).1

private theorem recip_antitone {a b : Nat} (hab : a ≤ b) (hb : b ≤ binary32.inf) :
    recip b ≤ recip a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [show recip 0 = binary32.inf by decide +kernel]
    exact recip_bound hb
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · rw [show recip binary32.inf = 0 by decide +kernel]
    exact Nat.zero_le _
  have pos := Nat.lt_of_lt_of_le ha hab
  rw [fdiv_nonneg_rn _ _ (by decide +kernel) hb (by decide +kernel) pos,
    fdiv_nonneg_rn _ _ (by decide +kernel) (Nat.lt_of_le_of_lt hab hb) (by decide +kernel) ha]
  exact round_mono _ (Division.positive binary32.nt pos) (Division.positive binary32.nt ha)
    (Nat.mul_le_mul_right _ (monotone binary32.nt hab))

private theorem mul_inf (f : Format) {x : Nat} (hx : 0 < x) (hf : x < f.inf) :
    fmul f .rn 0 x f.inf = f.inf := by
  have hs := Nat.lt_trans hf f.room
  simp [fmul, Fused.read, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt f.room,
    Nat.not_le.mpr hs, Nat.not_le.mpr f.room, Nat.not_lt.mpr (Nat.le_of_lt hf),
    Nat.ne_of_lt hf, Fused.Exact.mul, Nat.ne_of_gt (Division.positive f.nt hx),
    Fused.negative, Int.not_lt.mpr (Int.natCast_nonneg _), writeMode, Format.pack]

private theorem mul_mono (f : Format) {x a b : Nat} (hx : 0 < x) (hf : x < f.inf)
    (hab : a ≤ b) (hb : b ≤ f.inf) : fmul f .rn 0 x a ≤ fmul f .rn 0 x b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hab
  · exact Nat.le_refl _
  have hd : 0 < 2 ^ f.q := Nat.pow_pos (by decide +kernel)
  rw [fmul_nonneg_rn f 0 hf (Nat.lt_of_lt_of_le hab hb)]
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · rw [mul_inf f hx hf]
    exact (round_correct f hd _).1
  rw [fmul_nonneg_rn f 0 hf hb]
  exact round_mono f hd hd
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (monotone f.nt (Nat.le_of_lt hab))))

/-- Increasing the denominator can only decrease or preserve the product,
even when the reciprocal overflows. Both roundings use ties to even. -/
theorem antitone {x a b : Nat} (hx : 0 < x) (hf : x < binary32.inf)
    (hab : a ≤ b) (hb : b ≤ binary32.inf) : applyScale x b ≤ applyScale x a :=
  mul_mono binary32 hx hf (recip_antitone hab hb) (recip_bound (Nat.le_trans hab hb))

/-- A word skipped between adjacent denominators is unattainable for
every nonnegative denominator, regardless of how that denominator was computed. -/
theorem gap {x y d e : Nat} (hx : 0 < x) (hf : x < binary32.inf)
    (hd : d + 1 ≤ binary32.inf) (above : y < applyScale x d)
    (below : applyScale x (d + 1) < y) (he : e ≤ binary32.inf) :
    applyScale x e ≠ y := by
  rcases Nat.lt_or_ge d e with h | h
  · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (antitone hx hf h he) below)
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le above (antitone hx hf h (Nat.le_of_succ_le hd)))

theorem adjacent :
    applyScale 0x3e597068 0x3f1b6013 = 0x3eb320ff ∧
    applyScale 0x3e597068 0x3f1b6014 = 0x3eb320fd := by
  decide +kernel

theorem unreachable {d : Nat} (hd : d ≤ binary32.inf) :
    applyScale 0x3e597068 d ≠ 0x3eb320fe := by
  refine gap (d := 0x3f1b6013) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ hd
  · rw [adjacent.1]; decide +kernel
  · rw [adjacent.2]; decide +kernel

theorem value_adjacent :
    applyScale 0x3fd39fb6 0x40268a2b = 0x3f22a6aa ∧
    applyScale 0x3fd39fb6 0x40268a2c = 0x3f22a6a8 := by
  decide +kernel

theorem value_unreachable {d : Nat} (hd : d ≤ binary32.inf) :
    applyScale 0x3fd39fb6 d ≠ 0x3f22a6a9 := by
  refine gap (d := 0x40268a2b) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ hd
  · rw [value_adjacent.1]; decide +kernel
  · rw [value_adjacent.2]; decide +kernel

/-- A row with seven ones and nine zeros has this exact mean. Even
changing the root approximation arbitrarily cannot reproduce the
directly rounded result using a final binary32 reciprocal. -/
theorem seven_of_sixteen :
    fdiv binary32 .rn 0 0x40e00000 0x41800000 = 0x3ee00000 ∧
    RootReduction.direct 0x3ee00000 = 0x3fc1848f ∧
    recip (fsqrt binary32 .rn 0 0x3ee00000) = 0x3fc18490 ∧
    ∀ d ≤ binary32.inf, recip d ≠ 0x3fc1848f := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · symm
    apply (RootReduction.valid_iff (by decide +kernel) (by decide +kernel)).mp
    unfold RootReduction.valid
    decide +kernel
  · intro d hd
    rcases Nat.lt_or_ge 0x3f2953fd d with h | h
    · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt
        (recip_antitone (a := 0x3f2953fe) h hd) (by decide +kernel))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide +kernel)
        (recip_antitone h (by decide +kernel)))

end AsIf.Optimizations.ReciprocalGap
