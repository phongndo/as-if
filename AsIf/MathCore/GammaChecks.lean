import AsIf.MathCore.GammaPoly

/-!
The kernel checks behind the reference polynomial of `Γ(5/2+t)` on `[-1/2, 1/2]`: eight pieces of width `1/8` for
the second derivative of `log Γ(5/2+t) - log R(t)`, thirty-two pieces of width `1/32` for `|P - R|`, and the values
of `R` at the ends. `real/AsIfReal/GammaRef.lean` reads them.
-/

namespace AsIf.GammaPoly

set_option Elab.async false
set_option maxRecDepth 100000

theorem curve_lo : ∀ m : Nat, m < 4 → curveOk (2*(m:Int) - 7) 4 12 59 = true := by decide +kernel
theorem curve_hi : ∀ m : Nat, m < 4 → curveOk (2*(m:Int) + 1) 4 12 59 = true := by decide +kernel

theorem fit_0 : ∀ m : Nat, m < 8 → fitOk (2*(m:Int) - 31) 6 258 60 = true := by decide +kernel
theorem fit_1 : ∀ m : Nat, m < 8 → fitOk (2*(m:Int) - 15) 6 258 60 = true := by decide +kernel
theorem fit_2 : ∀ m : Nat, m < 8 → fitOk (2*(m:Int) + 1) 6 258 60 = true := by decide +kernel
theorem fit_3 : ∀ m : Nat, m < 8 → fitOk (2*(m:Int) + 17) 6 258 60 = true := by decide +kernel

/-- `polyP` holds the coefficients of `asif_tgamma_25_df` in `Source.lean`: the sums of the words `chi[i]` and
`clo[i]` for `t^i`, `i ≤ 11`, and the five words of the `fmaf` steps for `t^12, ..., t^16`. A word `w` is
`val w/2^149`, so `2^49` times a coefficient in units of `2^-100` is a sum of values. -/
theorem polyP_words : polyP.map (· * 2^49) = [
    EFT.Lane.val 0x3faa27d3#32 + EFT.Lane.val 0x33547b39#32, EFT.Lane.val 0x3f6f4ac3#32 + EFT.Lane.val 0xb0e58f6a#32,
    EFT.Lane.val 0x3f279127#32 + EFT.Lane.val 0xb2b481fe#32, EFT.Lane.val 0x3e81fb69#32 + EFT.Lane.val 0x327a4f0a#32,
    EFT.Lane.val 0x3de09c5c#32 + EFT.Lane.val 0x31149335#32, EFT.Lane.val 0x3ce854de#32 + EFT.Lane.val 0x2f9450cb#32,
    EFT.Lane.val 0x3c2a44e6#32 + EFT.Lane.val 0x2f55ce2b#32, EFT.Lane.val 0x3ad2af68#32 + EFT.Lane.val 0x2e11982b#32,
    EFT.Lane.val 0x3a45c7e7#32 + EFT.Lane.val 0x2ddc96c3#32, EFT.Lane.val 0x36844d8b#32 + EFT.Lane.val 0xa7b7f05a#32,
    EFT.Lane.val 0x38809e08#32 + EFT.Lane.val 0x2c4af30f#32, EFT.Lane.val 0xb756eba5#32 + EFT.Lane.val 0xa9efe3d4#32,
    EFT.Lane.val 0x36f38409#32, EFT.Lane.val 0xb6295de3#32, EFT.Lane.val 0x358f4843#32,
    EFT.Lane.val 0xb507d6af#32, EFT.Lane.val 0x345ae57d#32] := by decide +kernel

theorem at_lo : at0 (-1) 1 = 2^124 - 2740963786616 := by decide +kernel
theorem at_hi : at0 1 1 = 2^125 + 1827267423056 := by decide +kernel

end AsIf.GammaPoly
