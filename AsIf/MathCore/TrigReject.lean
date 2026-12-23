import AsIf.MathCore.TrigSep

/-!
The separation check fails on planted errors: a denominator that is not a convergent, a second
convergent below `2^24`, the row of the next binade, and a bound of `2^-29` for the binade `2^95` of
`16367173*2^72`.
-/

namespace AsIf.Trig.Reject
open AsIf.Trig

set_option Elab.async false

theorem sep_not_convergent : sepOk 96 { sepTab.getD 96 default with q0 := (sepTab.getD 96 default).q0 + 1 } = false := by
  decide +kernel

theorem sep_short : sepOk 96 { sepTab.getD 96 default with q1 := 2^24 - 1 } = false := by
  decide +kernel

theorem sep_next_binade : sepOk 97 (sepTab.getD 96 default) = false := by
  decide +kernel

theorem sep_too_strong : Nat.blt (2^325) (sepLo 96 (sepTab.getD 96 default)) = false := by
  decide +kernel

end AsIf.Trig.Reject
