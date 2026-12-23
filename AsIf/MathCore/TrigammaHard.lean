import AsIf.MathCore.TrigammaRuns
import AsIf.MathCore.TrigammaMain

/-! The inputs of the table of `as_if_trigammaf_cr` below `2^-22` are listed inputs of the sweeps. -/

namespace AsIf.Trigamma

/-- The lists of the binades below `2^-22`. -/
def tinySkip (b : Nat) : List Nat := if b < 39 then p38.skip else if b = 40 then p40.skip.filter n40.skip.contains else []

theorem hard_tiny : (hardWords.all fun w => !(Nat.blt (w.toNat % 2^31) 0x34800000) ||
    (tinySkip (w.toNat % 2^31 / 2^23 - 63)).contains (w.toNat % 2^23)) = true := by decide +kernel

end AsIf.Trigamma
