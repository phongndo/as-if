import AsIf.Optimizations.SoftmaxArgmax
import AsIf.Optimizations.SoftmaxCuts

/-!
How many distinct normalizers can the winner observe? For any positive
finite binary32 denominator at least one, only eight classes matter.
The ordinary serial sum needs two. This module treats rounded division
directly. Multiplication by a rounded reciprocal is a different program.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def Denominator (d : W) := one.toNat ≤ d.toNat ∧ d.toNat < F.inf

/-- Above 2^126 the reciprocal may be subnormal. -/
def limit (d : W) := if d.toNat ≤ 0x7e800000 then 1 else 7

private def last (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p (i+1) then i+1 else last p i

private theorem last_spec {p : Nat → Bool} (zero : p 0) (n : Nat) :
    last p n ≤ n ∧ p (last p n) ∧ ∀ i ≤ n, p i → i ≤ last p n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, zero, fun _ le _ => le⟩
  | succ n ih =>
    rw [last]
    split
    · exact ⟨Nat.le_refl _, ‹_›, fun _ le _ => le⟩
    · rename_i miss
      refine ⟨Nat.le.step ih.1, ih.2.1, ?_⟩
      intro i le yes
      have ne : i ≠ n+1 := by intro e; rw [e] at yes; contradiction
      exact ih.2.2 i (by omega) yes

def tied (d : W) (j : Nat) :=
  fdiv (BitVec.ofNat 32 (one.toNat-j)) d == fdiv one d

/-- Transmit only the largest predecessor distance that still ties. -/
def tag (d : W) : Nat := last (tied d) (limit d)

theorem tag_spec (d : W) : tag d ≤ limit d ∧ tied d (tag d) ∧
    ∀ j ≤ limit d, tied d j → j ≤ tag d :=
  last_spec (p := tied d) (by simp [tied]) _

theorem tag_bound (d : W) : tag d < 8 := by
  have h := (tag_spec d).1
  unfold limit at h
  split at h <;> omega

theorem short_tag {d : W} (normal : d.toNat ≤ 0x7e800000) :
    tag d = (fdiv prevOne d == fdiv one d).toNat := by
  simp only [tag, limit, ite_eq_left normal, last]
  change (if fdiv prevOne d == fdiv one d then 1 else 0) = _
  cases fdiv prevOne d == fdiv one d <;> rfl

private def quotient (i j : Nat) :=
  round F (value F.n j) (value F.n i * 2^F.q)

variable {a b d : W}

private theorem den_pos (hd : Denominator d) : 0 < value F.n d.toNat :=
  Division.positive F.nt (Nat.lt_of_lt_of_le (by decide : 0 < one.toNat) hd.1)

private theorem word {i : W} (hi : i.toNat ≤ one.toNat) (hd : Denominator d) :
    (fdiv i d).toNat = quotient i.toNat d.toNat := by
  have fi := Nat.lt_of_le_of_lt hi (by decide : one.toNat < F.inf)
  have fd := hd.2
  have nz := Nat.lt_of_lt_of_le (by decide : 0 < one.toNat) hd.1
  have si := Nat.lt_trans fi F.room
  have sd := Nat.lt_trans fd F.room
  have bound := (round_correct F (den_pos hd) (value F.n i.toNat * 2^F.q)).1
  unfold fdiv Real32.div Division.divide quotient
  simp only [Nat.mod_eq_of_lt si, Nat.mod_eq_of_lt sd, Nat.not_le.mpr si, Nat.not_le.mpr sd,
    decide_false, Bool.xor_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide : F.inf < 2^32))

private theorem mono {i j : Nat} (hd : Denominator d) (le : i ≤ j) :
    quotient i d.toNat ≤ quotient j d.toNat :=
  round_mono F (den_pos hd) (den_pos hd)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (value_le.mpr le)))

private theorem peak_bounds (hd : Denominator d) :
    2^21 ≤ quotient one.toNat d.toNat ∧ quotient one.toNat d.toNat ≤ one.toNat := by
  have high := value_le.mpr (show d.toNat ≤ 0x7f7fffff by
    have := hd.2; rw [F_inf] at this; omega)
  have low := value_le.mpr hd.1
  constructor
  · apply Nat.le_trans (by decide +kernel : 2^21 ≤ quotient one.toNat 0x7f7fffff)
    exact round_mono F (by decide +kernel) (den_pos hd) (Nat.mul_le_mul_right _ high)
  · apply Nat.le_trans _ (by decide +kernel : quotient one.toNat one.toNat ≤ one.toNat)
    exact round_mono F (den_pos hd) (by decide +kernel) (Nat.mul_le_mul_right _ low)

/-- Losing two numerator steps always changes a normal peak. Even
at the largest possible denominator losing eight steps is enough. -/
private theorem separated {i : Nat} (hd : Denominator d)
    (low : i < one.toNat - limit d) :
    quotient i d.toNat < quotient one.toNat d.toNat := by
  obtain ⟨lo, hi⟩ := peak_bounds hd
  have fin := Nat.lt_of_le_of_lt hi (by decide : one.toNat < F.inf)
  unfold limit at low
  split at low
  · rename_i small
    have normal : F.n ≤ quotient one.toNat d.toNat := by
      apply Nat.le_trans (by decide +kernel : F.n ≤ quotient one.toNat 0x7e800000)
      exact round_mono F (by decide +kernel) (den_pos hd)
        (Nat.mul_le_mul_right _ (value_le.mpr small))
    apply quotient_strict F (den_pos hd) F.nt (Nat.le_refl _) normal fin
    have bound := value_le.mpr (show i ≤ 0x3f7ffffe from Nat.le_of_lt_succ low)
    have step : value F.n 0x3f7ffffe = 2^149 - 2^126 := by decide +kernel
    rw [step] at bound
    rw [show F.q = 149 from rfl, show value F.n one.toNat = 2^149 by decide +kernel]
    rw [F_n] at bound ⊢
    omega
  · apply quotient_strict F (den_pos hd) (by decide : 0 < 2^21) (by decide) lo fin
    have bound := value_le.mpr (show i ≤ 0x3f7ffff8 from Nat.le_of_lt_succ low)
    have step : value F.n 0x3f7ffff8 = 2^149 - 2^128 := by decide +kernel
    rw [step] at bound
    rw [show F.q = 149 from rfl, show value F.n one.toNat = 2^149 by decide +kernel]
    omega

private theorem tied_iff (hd : Denominator d) (j : Nat) :
    tied d j = true ↔
    quotient (one.toNat-j) d.toNat = quotient one.toNat d.toNat := by
  have fit : (BitVec.ofNat 32 (one.toNat-j)).toNat = one.toNat-j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) one.isLt)]
  rw [tied, beq_iff_eq, ← BitVec.toNat_inj, word (by rw [fit]; omega) hd,
    word (Nat.le_refl _) hd, fit]

/-- The normalized value cannot exceed the peak. Equality depends
only on which side of the integer threshold the numerator falls. -/
theorem normalize (hd : Denominator d) (ha : a.toNat ≤ one.toNat) :
    (fdiv a d).toNat ≤ (fdiv one d).toNat ∧
    (fdiv a d = fdiv one d ↔ one.toNat - tag d ≤ a.toNat) := by
  have le := mono hd ha
  rw [← BitVec.toNat_inj (x := fdiv a d), word ha hd, word (Nat.le_refl _) hd]
  obtain ⟨_, yes, maximal⟩ := tag_spec d
  refine ⟨le, ⟨?_, ?_⟩⟩
  · intro eq
    have near := Nat.le_of_not_lt (fun far => Nat.ne_of_lt (separated hd far) eq)
    have h := maximal (one.toNat - a.toNat) (by omega)
      ((tied_iff hd _).mpr (by rw [Nat.sub_sub_self ha, eq]))
    omega
  · intro near
    have lower := mono hd near
    rw [(tied_iff hd _).mp yes] at lower
    exact Nat.le_antisymm le lower

/-- Pull back the observation through the correctly rounded exponential. -/
theorem classify (law : AntitoneExp) (hd : Denominator d) {z : W} (hz : Nonpositive z) :
    let a := as_if_expf_cr z
    (fdiv a d).toNat ≤ (fdiv one d).toNat ∧
    (fdiv a d = fdiv one d ↔ z.toNat % F.sign ≤ cutoff (tag d)) := by
  obtain ⟨bound, cuts⟩ := exp_cuts law hz
  obtain ⟨le, eq⟩ := normalize hd bound
  exact ⟨le, eq.trans (cuts _ (tag_bound d))⟩

theorem peak_le_one (hd : Denominator d) : (fdiv one d).toNat ≤ one.toNat := by
  rw [word (Nat.le_refl _) hd]
  exact (peak_bounds hd).2

/-- The rounded reciprocal is strictly above the smallest normal
through the predecessor of 2^126. At 2^126 it equals that normal. -/
theorem reciprocal_bound (hd : Denominator d) :
    2^21 ≤ (fdiv one d).toNat ∧ (F.n < (fdiv one d).toNat ↔ d.toNat < 0x7e800000) := by
  rw [word (Nat.le_refl _) hd]
  refine ⟨(peak_bounds hd).1, ?_, ?_⟩
  · intro high
    apply Nat.lt_of_not_ge
    intro big
    have le : quotient one.toNat d.toNat ≤ quotient one.toNat 0x7e800000 :=
      round_mono F (den_pos hd) (by decide +kernel) (Nat.mul_le_mul_right _ (value_le.mpr big))
    exact Nat.not_le_of_lt high (Nat.le_trans le (by decide +kernel))
  · intro small
    apply Nat.lt_of_lt_of_le (by decide +kernel : F.n < quotient one.toNat 0x7e7fffff)
    exact round_mono F (by decide +kernel) (den_pos hd)
      (Nat.mul_le_mul_right _ (value_le.mpr (Nat.le_of_lt_succ small)))

end AsIf.SoftmaxArgmax
