import AsIf.MathCore.Exp2m1Runs

/-! The error of the branch near 0 of `as_if_exp2m1f_cr` against the separation of each patch. -/

namespace AsIf.Exp2m1
open Power

/-- The largest `|x|` of a patch. -/
def patchTop (r : Patch) : Rat := ((max r.lo.natAbs (r.hi-1).natAbs : Nat) : Rat)/2^r.g

/-- `(3.05*A + 11*A^2)/2^48 + A^11/2^30 < rel*2^K/2^50` at the largest `A = |x|` of the patch, times
`2^50/2^K`. -/
def patchBudget (r : Patch) : Bool :=
  let A := patchTop r
  decide (r.K ≤ 0) && decide ((4*(305/100*A + 11*(A*A)) + 2^20*A^11)*2^(-r.K).toNat < r.rel)

theorem patches_budget : patches.all patchBudget = true := by decide +kernel

end AsIf.Exp2m1
