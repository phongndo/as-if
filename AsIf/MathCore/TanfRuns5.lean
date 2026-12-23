import AsIf.MathCore.TanfRun
import AsIf.MathCore.TanfSkips

/-!
The C code of `tanf` on the inputs next to a midpoint for 80 ≤ t < 100. Written by `.local/verify/selu/tan/emit.py`.
-/

namespace AsIf.Tanf

set_option Elab.async false
set_option maxRecDepth 100000

theorem runs80_0 : skipOk keys 80 (skip80.take 25) = true := by decide +kernel
theorem runs80_1 : skipOk keys 80 ((skip80.drop 25).take 25) = true := by decide +kernel
theorem runs80_2 : skipOk keys 80 (((skip80.drop 25).drop 25)) = true := by decide +kernel
theorem runs80 : skipOk keys 80 skip80 = true := skipOk_split 25 runs80_0 (skipOk_split 25 runs80_1 runs80_2)

theorem runs81_0 : skipOk keys 81 (skip81.take 25) = true := by decide +kernel
theorem runs81_1 : skipOk keys 81 ((skip81.drop 25).take 25) = true := by decide +kernel
theorem runs81_2 : skipOk keys 81 (((skip81.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs81_3 : skipOk keys 81 ((((skip81.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs81_4 : skipOk keys 81 (((((skip81.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs81 : skipOk keys 81 skip81 = true := skipOk_split 25 runs81_0 (skipOk_split 25 runs81_1 (skipOk_split 25 runs81_2 (skipOk_split 25 runs81_3 runs81_4)))

theorem runs82_0 : skipOk keys 82 (skip82.take 25) = true := by decide +kernel
theorem runs82_1 : skipOk keys 82 ((skip82.drop 25).take 25) = true := by decide +kernel
theorem runs82_2 : skipOk keys 82 (((skip82.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs82_3 : skipOk keys 82 ((((skip82.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs82 : skipOk keys 82 skip82 = true := skipOk_split 25 runs82_0 (skipOk_split 25 runs82_1 (skipOk_split 25 runs82_2 runs82_3))

theorem runs83_0 : skipOk keys 83 (skip83.take 25) = true := by decide +kernel
theorem runs83_1 : skipOk keys 83 ((skip83.drop 25).take 25) = true := by decide +kernel
theorem runs83_2 : skipOk keys 83 (((skip83.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs83_3 : skipOk keys 83 ((((skip83.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs83 : skipOk keys 83 skip83 = true := skipOk_split 25 runs83_0 (skipOk_split 25 runs83_1 (skipOk_split 25 runs83_2 runs83_3))

theorem runs84_0 : skipOk keys 84 (skip84.take 25) = true := by decide +kernel
theorem runs84_1 : skipOk keys 84 ((skip84.drop 25).take 25) = true := by decide +kernel
theorem runs84_2 : skipOk keys 84 (((skip84.drop 25).drop 25)) = true := by decide +kernel
theorem runs84 : skipOk keys 84 skip84 = true := skipOk_split 25 runs84_0 (skipOk_split 25 runs84_1 runs84_2)

theorem runs85_0 : skipOk keys 85 (skip85.take 25) = true := by decide +kernel
theorem runs85_1 : skipOk keys 85 ((skip85.drop 25).take 25) = true := by decide +kernel
theorem runs85_2 : skipOk keys 85 (((skip85.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs85_3 : skipOk keys 85 ((((skip85.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs85 : skipOk keys 85 skip85 = true := skipOk_split 25 runs85_0 (skipOk_split 25 runs85_1 (skipOk_split 25 runs85_2 runs85_3))

theorem runs86_0 : skipOk keys 86 (skip86.take 25) = true := by decide +kernel
theorem runs86_1 : skipOk keys 86 ((skip86.drop 25).take 25) = true := by decide +kernel
theorem runs86_2 : skipOk keys 86 (((skip86.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs86_3 : skipOk keys 86 ((((skip86.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs86 : skipOk keys 86 skip86 = true := skipOk_split 25 runs86_0 (skipOk_split 25 runs86_1 (skipOk_split 25 runs86_2 runs86_3))

theorem runs87_0 : skipOk keys 87 (skip87.take 25) = true := by decide +kernel
theorem runs87_1 : skipOk keys 87 ((skip87.drop 25).take 25) = true := by decide +kernel
theorem runs87_2 : skipOk keys 87 (((skip87.drop 25).drop 25)) = true := by decide +kernel
theorem runs87 : skipOk keys 87 skip87 = true := skipOk_split 25 runs87_0 (skipOk_split 25 runs87_1 runs87_2)

theorem runs88_0 : skipOk keys 88 (skip88.take 25) = true := by decide +kernel
theorem runs88_1 : skipOk keys 88 ((skip88.drop 25).take 25) = true := by decide +kernel
theorem runs88_2 : skipOk keys 88 (((skip88.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs88_3 : skipOk keys 88 ((((skip88.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs88 : skipOk keys 88 skip88 = true := skipOk_split 25 runs88_0 (skipOk_split 25 runs88_1 (skipOk_split 25 runs88_2 runs88_3))

theorem runs89_0 : skipOk keys 89 (skip89.take 25) = true := by decide +kernel
theorem runs89_1 : skipOk keys 89 ((skip89.drop 25).take 25) = true := by decide +kernel
theorem runs89_2 : skipOk keys 89 (((skip89.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs89_3 : skipOk keys 89 ((((skip89.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs89 : skipOk keys 89 skip89 = true := skipOk_split 25 runs89_0 (skipOk_split 25 runs89_1 (skipOk_split 25 runs89_2 runs89_3))

theorem runs90_0 : skipOk keys 90 (skip90.take 25) = true := by decide +kernel
theorem runs90_1 : skipOk keys 90 ((skip90.drop 25).take 25) = true := by decide +kernel
theorem runs90_2 : skipOk keys 90 (((skip90.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs90_3 : skipOk keys 90 ((((skip90.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs90 : skipOk keys 90 skip90 = true := skipOk_split 25 runs90_0 (skipOk_split 25 runs90_1 (skipOk_split 25 runs90_2 runs90_3))

theorem runs91_0 : skipOk keys 91 (skip91.take 25) = true := by decide +kernel
theorem runs91_1 : skipOk keys 91 ((skip91.drop 25).take 25) = true := by decide +kernel
theorem runs91_2 : skipOk keys 91 (((skip91.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs91_3 : skipOk keys 91 ((((skip91.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs91 : skipOk keys 91 skip91 = true := skipOk_split 25 runs91_0 (skipOk_split 25 runs91_1 (skipOk_split 25 runs91_2 runs91_3))

theorem runs92_0 : skipOk keys 92 (skip92.take 25) = true := by decide +kernel
theorem runs92_1 : skipOk keys 92 ((skip92.drop 25).take 25) = true := by decide +kernel
theorem runs92_2 : skipOk keys 92 (((skip92.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs92_3 : skipOk keys 92 ((((skip92.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs92 : skipOk keys 92 skip92 = true := skipOk_split 25 runs92_0 (skipOk_split 25 runs92_1 (skipOk_split 25 runs92_2 runs92_3))

theorem runs93_0 : skipOk keys 93 (skip93.take 25) = true := by decide +kernel
theorem runs93_1 : skipOk keys 93 ((skip93.drop 25).take 25) = true := by decide +kernel
theorem runs93_2 : skipOk keys 93 (((skip93.drop 25).drop 25)) = true := by decide +kernel
theorem runs93 : skipOk keys 93 skip93 = true := skipOk_split 25 runs93_0 (skipOk_split 25 runs93_1 runs93_2)

theorem runs94_0 : skipOk keys 94 (skip94.take 25) = true := by decide +kernel
theorem runs94_1 : skipOk keys 94 ((skip94.drop 25).take 25) = true := by decide +kernel
theorem runs94_2 : skipOk keys 94 (((skip94.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs94_3 : skipOk keys 94 ((((skip94.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs94 : skipOk keys 94 skip94 = true := skipOk_split 25 runs94_0 (skipOk_split 25 runs94_1 (skipOk_split 25 runs94_2 runs94_3))

theorem runs95_0 : skipOk keys 95 (skip95.take 25) = true := by decide +kernel
theorem runs95_1 : skipOk keys 95 ((skip95.drop 25).take 25) = true := by decide +kernel
theorem runs95_2 : skipOk keys 95 (((skip95.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs95_3 : skipOk keys 95 ((((skip95.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs95 : skipOk keys 95 skip95 = true := skipOk_split 25 runs95_0 (skipOk_split 25 runs95_1 (skipOk_split 25 runs95_2 runs95_3))

theorem runs96_0 : skipOk keys 96 (skip96.take 25) = true := by decide +kernel
theorem runs96_1 : skipOk keys 96 ((skip96.drop 25).take 25) = true := by decide +kernel
theorem runs96_2 : skipOk keys 96 (((skip96.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs96_3 : skipOk keys 96 ((((skip96.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs96 : skipOk keys 96 skip96 = true := skipOk_split 25 runs96_0 (skipOk_split 25 runs96_1 (skipOk_split 25 runs96_2 runs96_3))

theorem runs97_0 : skipOk keys 97 (skip97.take 25) = true := by decide +kernel
theorem runs97_1 : skipOk keys 97 ((skip97.drop 25).take 25) = true := by decide +kernel
theorem runs97_2 : skipOk keys 97 (((skip97.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs97_3 : skipOk keys 97 ((((skip97.drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs97 : skipOk keys 97 skip97 = true := skipOk_split 25 runs97_0 (skipOk_split 25 runs97_1 (skipOk_split 25 runs97_2 runs97_3))

theorem runs98_0 : skipOk keys 98 (skip98.take 25) = true := by decide +kernel
theorem runs98_1 : skipOk keys 98 ((skip98.drop 25).take 25) = true := by decide +kernel
theorem runs98_2 : skipOk keys 98 (((skip98.drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs98_3 : skipOk keys 98 ((((skip98.drop 25).drop 25).drop 25).take 25) = true := by decide +kernel
theorem runs98_4 : skipOk keys 98 (((((skip98.drop 25).drop 25).drop 25).drop 25)) = true := by decide +kernel
theorem runs98 : skipOk keys 98 skip98 = true := skipOk_split 25 runs98_0 (skipOk_split 25 runs98_1 (skipOk_split 25 runs98_2 (skipOk_split 25 runs98_3 runs98_4)))

theorem runs99_0 : skipOk keys 99 (skip99.take 25) = true := by decide +kernel
theorem runs99_1 : skipOk keys 99 ((skip99.drop 25).take 25) = true := by decide +kernel
theorem runs99_2 : skipOk keys 99 (((skip99.drop 25).drop 25)) = true := by decide +kernel
theorem runs99 : skipOk keys 99 skip99 = true := skipOk_split 25 runs99_0 (skipOk_split 25 runs99_1 runs99_2)

theorem allRuns5 : ∀ t, 80 ≤ t → t < 100 → skipOk keys t (skipAt t) = true := by
  intro t a b
  have h : t = 80 ∨ t = 81 ∨ t = 82 ∨ t = 83 ∨ t = 84 ∨ t = 85 ∨ t = 86 ∨ t = 87 ∨ t = 88 ∨ t = 89 ∨ t = 90 ∨ t = 91 ∨ t = 92 ∨ t = 93 ∨ t = 94 ∨ t =
    95 ∨ t = 96 ∨ t = 97 ∨ t = 98 ∨ t = 99 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runs80
  · exact runs81
  · exact runs82
  · exact runs83
  · exact runs84
  · exact runs85
  · exact runs86
  · exact runs87
  · exact runs88
  · exact runs89
  · exact runs90
  · exact runs91
  · exact runs92
  · exact runs93
  · exact runs94
  · exact runs95
  · exact runs96
  · exact runs97
  · exact runs98
  · exact runs99

end AsIf.Tanf
