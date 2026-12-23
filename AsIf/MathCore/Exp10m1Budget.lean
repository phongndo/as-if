import AsIf.MathCore.Exp10m1Runs

/-! The error of the branch near 0 of `as_if_exp10m1f_cr` against the separation of each patch. -/

namespace AsIf.Exp10m1
open Power

/-- The largest `|x|` of a patch. -/
def patchTop (r : Patch) : Rat := ((max r.lo.natAbs (r.hi-1).natAbs : Nat) : Rat)/2^r.g

/-- `(11.4*A + c*A^2)/2^48 + 27/100000*A^11 < rel*2^K/2^50` at the largest `A = |x|` of the patch, times
`2^50/2^K`: `c` is 122 up to `A = 1/16`, else 288. -/
def patchBudget (r : Patch) : Bool :=
  let A := patchTop r
  let c : Rat := if A ≤ 1/16 then 122 else 288
  decide (r.K ≤ 0) && decide ((4*(114/10*A + c*(A*A)) + 2^50*27/100000*A^11)*2^(-r.K).toNat < r.rel)

theorem patches_budget : patches.all patchBudget = true := by decide +kernel

end AsIf.Exp10m1
