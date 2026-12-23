import AsIf.MathCore.TgammaPoly

/-! The error bound of `asif_tgamma_25_df` on 32 ranges of its argument. -/

namespace AsIf.Tgamma
open MathCore
open BesselI (size)

/-- The middle of the range `i` of width 1/32. -/
def middle (i : Nat) : Rat := (2*(i:Rat) - 31)/64

/-- The coefficient of `t` and the higher ones do not outweigh the constant term. -/
def leadOk (μ δ : Rat) : Bool :=
  let n := pairRun μ δ 0 (lowT.take 11) (wordRun μ δ 0 highT start)
  n.1 && decide (1/2^60 ≤ n.2.A*((size μ + δ + 0/2^48)*(1+1/2^20))) && decide (n.2.A*((size μ + δ + 0/2^48)*(1+1/2^20)) ≤ 1)

theorem spans_ok : ((List.range 32).all fun i => polyOk (middle i) (1/64) 0 (78/10)) = true := by decide +kernel
theorem leads_ok : ((List.range 32).all fun i => leadOk (middle i) (1/64)) = true := by decide +kernel

end AsIf.Tgamma
