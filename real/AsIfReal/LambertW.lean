import AsIfReal.LambertWLast
import AsIf.MathCore.LambertWAll

/-!
`as_if_lambert_w0f_cr`, the principal branch of the Lambert W function, is correctly rounded. The two
theorems cover every 32-bit input.
-/

namespace AsIfReal
open AsIf AsIf.Lam AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_lambert_w0f_cr` is correctly rounded.** `lambertW x` is the only `w ≥ -1` with `w * e^w = x`
(`lambertW_spec`, `lambertW_eq`), and it exists exactly for `x ≥ -1/e`. For every finite input in that
domain other than a zero, the result is the binary32 number nearest to it, ties to even, with its sign.
A zero gives itself. -/
theorem lambert_w0f_correct {x : BitVec 32} (fx : finite x) (dom : -exp (-1) ≤ real x) :
    (real x = 0 ∧ lambertW (real x) = 0 ∧ as_if_lambert_w0f_cr x = x) ∨
    Rounds (lambertW (real x)) (as_if_lambert_w0f_cr x) := by
  have h2 := (LambertW.domain_iff fx).mp dom
  have fin : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  by_cases z : x.toNat % 2^31 = 0
  · left
    have r : real x = 0 := by
      have c := (val_code x).1
      rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
      unfold real; rw [c]; simp
    refine ⟨r, ?_, of_zero z⟩
    rw [r]
    exact (lambertW_eq (w := 0) (by norm_num) (by simp)).symm
  right
  by_cases t : x.toNat % 2^31 < 0x32800000
  · rw [of_tiny t]; exact LambertW.tiny_rounds z t dom
  by_cases soft : x ∈ hardWords
  · rw [hard_words] at soft
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp soft
    rw [of_hard hp]
    exact LambertW.table_rounds (List.all_eq_true.mp entries_ok p hp)
      (Nat.blt_eq.mp (List.all_eq_true.mp hard_small p hp)) dom
  rw [Lam.ordinary (by omega) (by omega) soft]
  by_cases tie : x ∈ ties.map Tie.x
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp tie
    rw [tieOk_sound (LambertW.library fx p.a p.b) (List.all_eq_true.mp ties_ok p hp)]
    exact LambertW.table_rounds (p := (p.x, p.y)) (List.all_eq_true.mp ties_entries p hp)
      (Nat.blt_eq.mp (List.all_eq_true.mp ties_small p hp)) dom
  · refine LambertW.ordinary_rounds runs_cover runs_proved fx (by omega) h2 ?_
    unfold exempt
    rw [List.mem_append, not_or]
    exact ⟨soft, tie⟩

/-- The remaining inputs. Below `-1/e`, where no real `w` has `w * e^w = x`, and at `-∞` the result is a
NaN. `+∞` and the zeros give themselves, and a NaN gives a NaN. -/
theorem lambert_w0f_special : as_if_lambert_w0f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_lambert_w0f_cr 0xff800000#32 = 0x7fc00000#32 ∧
    as_if_lambert_w0f_cr 0x00000000#32 = 0x00000000#32 ∧
    as_if_lambert_w0f_cr 0x80000000#32 = 0x80000000#32 ∧
    (∀ x : BitVec 32, finite x → real x < -exp (-1) → as_if_lambert_w0f_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_lambert_w0f_cr x).toNat % 2^31 := by
  refine ⟨of_top, of_low (by decide) (by decide), of_zero (by decide), of_zero (by decide),
    fun x fx h => lambert_w0f_below fx h, fun x h => ?_⟩
  rw [Lam.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
