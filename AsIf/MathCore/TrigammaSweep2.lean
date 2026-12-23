import AsIf.MathCore.TrigammaRuns

/-! Sweeps over binades of `trigammaf`, eight pieces per check. Written by `.local/verify/gam/gen_sweep.py`. -/

namespace AsIf.Trigamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

theorem n39_s0 : n39.part 0 8 = true := by decide +kernel
theorem n39_s1 : n39.part 8 8 = true := by decide +kernel
theorem n39_s2 : n39.part 16 8 = true := by decide +kernel
theorem n39_s3 : n39.part 24 8 = true := by decide +kernel
theorem n39_s4 : n39.part 32 8 = true := by decide +kernel
theorem n39_s5 : n39.part 40 8 = true := by decide +kernel
theorem n39_s6 : n39.part 48 8 = true := by decide +kernel
theorem n39_s7 : n39.part 56 8 = true := by decide +kernel
theorem n39_clear :
    n39.part 0 8 = true ∧ n39.part 8 8 = true ∧ n39.part 16 8 = true ∧ n39.part 24 8 = true ∧
    n39.part 32 8 = true ∧ n39.part 40 8 = true ∧ n39.part 48 8 = true ∧ n39.part 56 8 = true :=
  ⟨n39_s0, n39_s1, n39_s2, n39_s3, n39_s4, n39_s5, n39_s6, n39_s7⟩

theorem n40_s0 : n40.part 0 8 = true := by decide +kernel
theorem n40_s1 : n40.part 8 8 = true := by decide +kernel
theorem n40_s2 : n40.part 16 8 = true := by decide +kernel
theorem n40_s3 : n40.part 24 8 = true := by decide +kernel
theorem n40_s4 : n40.part 32 8 = true := by decide +kernel
theorem n40_s5 : n40.part 40 8 = true := by decide +kernel
theorem n40_s6 : n40.part 48 8 = true := by decide +kernel
theorem n40_s7 : n40.part 56 8 = true := by decide +kernel
theorem n40_clear :
    n40.part 0 8 = true ∧ n40.part 8 8 = true ∧ n40.part 16 8 = true ∧ n40.part 24 8 = true ∧
    n40.part 32 8 = true ∧ n40.part 40 8 = true ∧ n40.part 48 8 = true ∧ n40.part 56 8 = true :=
  ⟨n40_s0, n40_s1, n40_s2, n40_s3, n40_s4, n40_s5, n40_s6, n40_s7⟩

theorem n41_s0 : n41.part 0 8 = true := by decide +kernel
theorem n41_s1 : n41.part 8 8 = true := by decide +kernel
theorem n41_s2 : n41.part 16 8 = true := by decide +kernel
theorem n41_s3 : n41.part 24 8 = true := by decide +kernel
theorem n41_s4 : n41.part 32 8 = true := by decide +kernel
theorem n41_s5 : n41.part 40 8 = true := by decide +kernel
theorem n41_s6 : n41.part 48 8 = true := by decide +kernel
theorem n41_s7 : n41.part 56 8 = true := by decide +kernel
theorem n41_clear :
    n41.part 0 8 = true ∧ n41.part 8 8 = true ∧ n41.part 16 8 = true ∧ n41.part 24 8 = true ∧
    n41.part 32 8 = true ∧ n41.part 40 8 = true ∧ n41.part 48 8 = true ∧ n41.part 56 8 = true :=
  ⟨n41_s0, n41_s1, n41_s2, n41_s3, n41_s4, n41_s5, n41_s6, n41_s7⟩

theorem p42_s0 : p42.part 0 8 = true := by decide +kernel
theorem p42_s1 : p42.part 8 8 = true := by decide +kernel
theorem p42_s2 : p42.part 16 8 = true := by decide +kernel
theorem p42_s3 : p42.part 24 8 = true := by decide +kernel
theorem p42_s4 : p42.part 32 8 = true := by decide +kernel
theorem p42_s5 : p42.part 40 8 = true := by decide +kernel
theorem p42_s6 : p42.part 48 8 = true := by decide +kernel
theorem p42_s7 : p42.part 56 8 = true := by decide +kernel
theorem p42_clear :
    p42.part 0 8 = true ∧ p42.part 8 8 = true ∧ p42.part 16 8 = true ∧ p42.part 24 8 = true ∧
    p42.part 32 8 = true ∧ p42.part 40 8 = true ∧ p42.part 48 8 = true ∧ p42.part 56 8 = true :=
  ⟨p42_s0, p42_s1, p42_s2, p42_s3, p42_s4, p42_s5, p42_s6, p42_s7⟩

end AsIf.Trigamma
