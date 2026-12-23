import AsIfReal.Exp10m1Cases

/-!
# `exp10m1f` is correctly rounded

For every finite binary32 input `x ≠ ±0`, `as_if_exp10m1f_cr x` is `10^x - 1` rounded to nearest, ties to
even. Zeros keep their sign, `+inf` gives `+inf`, `-inf` gives -1, NaN gives NaN.
-/

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Exp10m1

/-- **`exp10m1f` is correctly rounded** for every finite input. -/
theorem exp10m1f_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_exp10m1f_cr x = x) ∨ Rounds ((10:ℝ)^(real x) - 1) (as_if_exp10m1f_cr x) := by
  have f := AsIf.Exp.fields fx
  have lt := x.isLt
  by_cases z : x.toNat % 2^31 = 0
  · left; refine ⟨?_, AsIf.Exp10m1.of_zero z⟩
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 10), mul_comm (log 10)]
  by_cases low : 2^31 ≤ x.toNat ∧ 0x41000000 ≤ x.toNat % 2^31
  · rw [AsIf.Exp10m1.of_low low.1 low.2 (by omega)]; exact low_case low.1 low.2
  by_cases high : x.toNat < 2^31 ∧ 0x421a209b ≤ x.toNat % 2^31
  · rw [AsIf.Exp10m1.of_high high.1 high.2 (by omega)]; exact high_case high.1 high.2
  replace low : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41000000 := fun h => by
    by_contra c; exact low ⟨h, by omega⟩
  replace high : x.toNat < 2^31 → x.toNat % 2^31 < 0x421a209b := fun h => by
    by_contra c; exact high ⟨h, by omega⟩
  by_cases hard : x ∈ AsIf.Exp10m1.hardWords
  · exact table_case hard low high
  rw [AsIf.Exp10m1.ordinary z (by omega) low high hard]
  have top : x.toNat % 2^31 < 0x421a209b := by
    by_cases p : 2^31 ≤ x.toNat
    · have := low p; omega
    · have := high (by omega); omega
  by_cases tn : x.toNat % 2^31 < 0x25000000
  · exact tiny_case (by omega) tn hard
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  by_cases n : x.toNat % 2^31 ≤ 0x3e000000
  · have o := AsIf.Exp10m1.outcome_near (by omega) n
    by_cases q : x.toNat % 2^31 = 0x3e000000
    · -- `|x| = 1/8` is the end of a patch.
      have g26 : g = 26 := by omega
      have se : s = 2^23 ∨ s = -2^23 := by omega
      subst g26
      refine patch_case fx (g := 27) (s := 2*s) (by omega) (by omega) (by omega) (.inr ⟨rfl, by omega⟩)
        (by rw [e]; ring) ?_ hard o
      rw [← w]
      rcases se with se | se <;> rw [se] <;> decide
    by_cases l : 61 ≤ g
    · exact near_line_case fx l (by omega) s1 s2 e w hard o
    · exact patch_case fx (by omega) (by omega) s1 (.inl s2) e w hard o
  · have o := AsIf.Exp10m1.outcome_far (x := x) (by omega)
    have neg : s < 0 → 2^31 ≤ x.toNat := sg.mp
    have pos : 0 < s → x.toNat < 2^31 := fun h => by
      by_contra c; have := sg.mpr (by omega); omega
    have hl := low
    have hh := high
    exact span_case fx (by omega) (by omega) s1 s2 (fun _ => by omega)
      (fun h t => by have := hh (pos h); omega) (fun h => by have := hl (neg h); omega) e w hard o

/-- **Special inputs of `exp10m1f`**: `+inf ↦ +inf`, `-inf ↦ -1`, NaN stays NaN. -/
theorem exp10m1f_special : as_if_exp10m1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_exp10m1f_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_exp10m1f_cr x).toNat % 2^31 := by
  refine ⟨AsIf.Exp10m1.of_high (by decide) (by decide) (by decide),
    AsIf.Exp10m1.of_low (by decide) (by decide) (by decide), fun x h => ?_⟩
  rw [AsIf.Exp10m1.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
