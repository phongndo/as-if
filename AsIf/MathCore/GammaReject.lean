import AsIf.MathCore.GammaChecks

/-!
The checks of `GammaChecks` fail on planted errors: the low word of the constant coefficient of `P` one unit in
the last place off (`2^-48`), the leading coefficient of `P` with the wrong sign, the reference polynomial with
`2^-55` added to its coefficient of `t^2`, and a wrong word in the link of `polyP` to the C code.
-/

namespace AsIf.GammaPoly

set_option Elab.async false
set_option maxRecDepth 100000

/-- Adds `d` to the coefficient of `t^i`. -/
def bump : List Int → Nat → Int → List Int
  | [], _, _ => []
  | a::l, 0, d => (a+d) :: l
  | a::l, i+1, d => a :: bump l i d

theorem reject_low : fitWith (bump polyP 0 (2^52)) 1 6 258 60 = false := by decide +kernel
theorem reject_sign : fitWith (bump polyP 16 (-2*258427301214429221224448)) 31 6 258 60 = false := by decide +kernel
theorem reject_curve : curveWith (bump refR 2 (2^45)) 1 4 12 59 = false := by decide +kernel

/-- `polyP_words` fails when `clo[0]` is one unit in the last place off. -/
theorem reject_word : (polyP.map (· * 2^49)).head? ≠
    some (EFT.Lane.val 0x3faa27d3#32 + EFT.Lane.val 0x33547b3a#32) := by decide +kernel

end AsIf.GammaPoly
