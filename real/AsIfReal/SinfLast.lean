import AsIfReal.SinfBinade

/-!
`sinf` and `cosf` for all inputs, from the checks of the 129 binades.
-/

namespace AsIfReal.Sinf
open AsIf AsIf.Trig AsIf.Sinf AsIf.MathCore AsIf.EFT.Lane AsIfReal AsIfReal.Trig Real
open AsIf.Trig.Reduce (sinBody cosBody)

theorem sinf_of (H : ∀ t, 11 ≤ t → t < 140 → Done t) {x : W} (fx : finite x) :
    (real x = 0 ∧ as_if_sinf_cr x = x) ∨ Rounds (sin (real x)) (as_if_sinf_cr x) := by
  have top : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_inf] at fx
  by_cases small : x.toNat % 2^31 < 0x3f490fdb
  · exact sinf_small small
  right
  have ma := mag_eq x
  have lt := x.isLt
  by_cases hard : (x &&& 0x7fffffff#32) ∈ sinHard
  · obtain ⟨R, S⟩ := sin_hard hard
    by_cases s : x.toNat < 2^31
    · rw [← mag_self s]; exact R
    · have e : as_if_sinf_cr x = as_if_sinf_cr ((x &&& 0x7fffffff#32) ||| 0x80000000#32) := by rw [mag_or (by omega)]
      rw [e, S, real_flip (by omega), sin_neg]
      exact Trig.rounds_flip R
  · rw [sin_main (by omega) (by omega) hard]
    have R := (H ((x &&& 0x7fffffff#32).toNat/2^23 - 115) (by omega) (by omega) (x := x &&& 0x7fffffff#32) (by omega)
        (by omega) (by omega)).1.resolve_left hard
    change Rounds _ (sinMag (x &&& 0x7fffffff#32)) at R
    have sign := sign_eq x
    by_cases s : x.toNat < 2^31
    · rw [show x &&& 0x80000000#32 = 0#32 from BitVec.eq_of_toNat_eq (by rw [sign]; change _ = 0; omega), BitVec.xor_zero]
      rw [mag_self s] at R ⊢; exact R
    · rw [show x &&& 0x80000000#32 = 0x80000000#32 from BitVec.eq_of_toNat_eq (by rw [sign]; change _ = 2^31; omega),
        real_flip (by omega), sin_neg]
      exact Trig.rounds_flip R

theorem cosf_of (H : ∀ t, 11 ≤ t → t < 140 → Done t) {x : W} (fx : finite x) : Rounds (cos (real x)) (as_if_cosf_cr x) := by
  have top : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_inf] at fx
  by_cases small : x.toNat % 2^31 < 0x3f490fdb
  · exact cosf_small small
  have ma := mag_eq x
  have lt := x.isLt
  have ca : cos (real x) = cos (real (x &&& 0x7fffffff#32)) := by rw [Hyp.mag_real, cos_abs]
  rw [ca]
  by_cases hard : (x &&& 0x7fffffff#32) ∈ cosHard
  · obtain ⟨R, S⟩ := cos_hard hard
    by_cases s : x.toNat < 2^31
    · have e : as_if_cosf_cr x = as_if_cosf_cr (x &&& 0x7fffffff#32) := by rw [mag_self s]
      rw [e]; exact R
    · have e : as_if_cosf_cr x = as_if_cosf_cr ((x &&& 0x7fffffff#32) ||| 0x80000000#32) := by rw [mag_or (by omega)]
      rw [e, S]; exact R
  · rw [cos_main (by omega) (by omega) hard]
    exact (H ((x &&& 0x7fffffff#32).toNat/2^23 - 115) (by omega) (by omega) (x := x &&& 0x7fffffff#32) (by omega)
        (by omega) (by omega)).2.resolve_left hard

/-- `x - x` for an infinity or a NaN. -/
theorem sub_self_special {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : fsub x x = 0x7fc00000#32 := by
  have lt := x.isLt
  rcases (by omega : x.toNat = 0x7f800000 ∨ x.toNat = 0xff800000 ∨ 0x7f800000 < x.toNat % 2^31) with c | c | c
  · rw [show x = 0x7f800000#32 from BitVec.eq_of_toNat_eq c]; decide +kernel
  · rw [show x = 0xff800000#32 from BitVec.eq_of_toNat_eq c]; decide +kernel
  · have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left c
    change EFT.Lane.add x (EFT.Lane.neg x) = _
    unfold EFT.Lane.add
    rw [nan]
    generalize Fused.read F (EFT.Lane.neg x).toNat = r
    cases r <;> rfl

end AsIfReal.Sinf
