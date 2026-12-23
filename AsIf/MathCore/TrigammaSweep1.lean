import AsIf.MathCore.TrigammaRuns

/-! Sweeps over binades of `trigammaf`, eight pieces per check. Written by `.local/verify/gam/gen_sweep.py`. -/

namespace AsIf.Trigamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

theorem p38_s0 : p38.part 0 8 = true := by decide +kernel
theorem p38_s1 : p38.part 8 8 = true := by decide +kernel
theorem p38_s2 : p38.part 16 8 = true := by decide +kernel
theorem p38_s3 : p38.part 24 8 = true := by decide +kernel
theorem p38_s4 : p38.part 32 8 = true := by decide +kernel
theorem p38_s5 : p38.part 40 8 = true := by decide +kernel
theorem p38_s6 : p38.part 48 8 = true := by decide +kernel
theorem p38_s7 : p38.part 56 8 = true := by decide +kernel
theorem p38_clear :
    p38.part 0 8 = true ∧ p38.part 8 8 = true ∧ p38.part 16 8 = true ∧ p38.part 24 8 = true ∧
    p38.part 32 8 = true ∧ p38.part 40 8 = true ∧ p38.part 48 8 = true ∧ p38.part 56 8 = true :=
  ⟨p38_s0, p38_s1, p38_s2, p38_s3, p38_s4, p38_s5, p38_s6, p38_s7⟩

theorem p39_s0 : p39.part 0 8 = true := by decide +kernel
theorem p39_s1 : p39.part 8 8 = true := by decide +kernel
theorem p39_s2 : p39.part 16 8 = true := by decide +kernel
theorem p39_s3 : p39.part 24 8 = true := by decide +kernel
theorem p39_s4 : p39.part 32 8 = true := by decide +kernel
theorem p39_s5 : p39.part 40 8 = true := by decide +kernel
theorem p39_s6 : p39.part 48 8 = true := by decide +kernel
theorem p39_s7 : p39.part 56 8 = true := by decide +kernel
theorem p39_clear :
    p39.part 0 8 = true ∧ p39.part 8 8 = true ∧ p39.part 16 8 = true ∧ p39.part 24 8 = true ∧
    p39.part 32 8 = true ∧ p39.part 40 8 = true ∧ p39.part 48 8 = true ∧ p39.part 56 8 = true :=
  ⟨p39_s0, p39_s1, p39_s2, p39_s3, p39_s4, p39_s5, p39_s6, p39_s7⟩

theorem p40_s0 : p40.part 0 8 = true := by decide +kernel
theorem p40_s1 : p40.part 8 8 = true := by decide +kernel
theorem p40_s2 : p40.part 16 8 = true := by decide +kernel
theorem p40_s3 : p40.part 24 8 = true := by decide +kernel
theorem p40_s4 : p40.part 32 8 = true := by decide +kernel
theorem p40_s5 : p40.part 40 8 = true := by decide +kernel
theorem p40_s6 : p40.part 48 8 = true := by decide +kernel
theorem p40_s7 : p40.part 56 8 = true := by decide +kernel
theorem p40_clear :
    p40.part 0 8 = true ∧ p40.part 8 8 = true ∧ p40.part 16 8 = true ∧ p40.part 24 8 = true ∧
    p40.part 32 8 = true ∧ p40.part 40 8 = true ∧ p40.part 48 8 = true ∧ p40.part 56 8 = true :=
  ⟨p40_s0, p40_s1, p40_s2, p40_s3, p40_s4, p40_s5, p40_s6, p40_s7⟩

theorem p41_s0 : p41.part 0 8 = true := by decide +kernel
theorem p41_s1 : p41.part 8 8 = true := by decide +kernel
theorem p41_s2 : p41.part 16 8 = true := by decide +kernel
theorem p41_s3 : p41.part 24 8 = true := by decide +kernel
theorem p41_s4 : p41.part 32 8 = true := by decide +kernel
theorem p41_s5 : p41.part 40 8 = true := by decide +kernel
theorem p41_s6 : p41.part 48 8 = true := by decide +kernel
theorem p41_s7 : p41.part 56 8 = true := by decide +kernel
theorem p41_clear :
    p41.part 0 8 = true ∧ p41.part 8 8 = true ∧ p41.part 16 8 = true ∧ p41.part 24 8 = true ∧
    p41.part 32 8 = true ∧ p41.part 40 8 = true ∧ p41.part 48 8 = true ∧ p41.part 56 8 = true :=
  ⟨p41_s0, p41_s1, p41_s2, p41_s3, p41_s4, p41_s5, p41_s6, p41_s7⟩

end AsIf.Trigamma
