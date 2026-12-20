import AsIf.Optimizations.TanhErfCompare
import AsIf.Optimizations.ActivationPlateau

/-!
Rounding results for finite binary32 inputs, independently of a particular
kernel. A binary64 rounding of the exact real expression and a graph
with multiple binary64 operations are distinct specifications.
-/

namespace AsIf.SoftplusCompare

open AsIf.TanhErfCompare

/-- Double order-reversal (`logsigmoid(x) = -softplus(-x)`) preserves monotonicity on any
bounded ordinal interval `[0, N]` into `[0, M]`. -/
theorem logsigmoid_neg_monotone {f : Nat → Nat} {N M : Nat}
    (hf : ∀ a b, a ≤ b → f a ≤ f b)
    {x y : Nat} (hxy : x ≤ y) :
    M - f (N - x) ≤ M - f (N - y) := by
  have hrev : N - y ≤ N - x := Nat.sub_le_sub_left hxy N
  have hfle : f (N - y) ≤ f (N - x) := hf (N - y) (N - x) hrev
  exact Nat.sub_le_sub_left hfle M

open Format ActivationBoundary

theorem softplus_zero_plateau_refutation :
    rounded binary32 .softplus 0xc2cff1b4 1 ∧
    ∀ x, 0xc2cff1b5 ≤ x → x < 0xff800000 → rounded binary32 .softplus x 0 :=
  ⟨certified (by decide +kernel), fun _ hx hf => ActivationPlateau.softplus_zero hx hf⟩

theorem softplus_logsigmoid_f64_double_rounding_traps :
    rounded binary32 .softplus 0x39ea41d0 0x3f3180bd ∧
    rounded binary64 .softplus 0x39ea41d0 0x3fe6301790000000 ∧
    IEEE754.f64ToF32Mode .rn 0x3fe6301790000000 = 0x3f3180bc ∧
    rounded binary32 .logsigmoid 0xb9ea41d0 0xbf3180bd ∧
    rounded binary64 .logsigmoid 0xb9ea41d0 0xbfe6301790000000 ∧
    IEEE754.f64ToF32Mode .rn 0xbfe6301790000000 = 0xbf3180bc :=
  ⟨certified (by decide +kernel), certified (by decide +kernel), by decide +kernel,
    certified (by decide +kernel), certified (by decide +kernel), by decide +kernel⟩

private def add := IEEE754.fadd binary64 .rn 0x7ff8000000000000
private def mul := IEEE754.fmul binary64 .rn 0x7ff8000000000000
private def div := IEEE754.fdiv binary64 .rn 0x7ff8000000000000

/-- Binary64 evaluation, with e = RN64(exp(x)), w = RN64(e * RN64(e + 2)).
When divideFirst is true, round w/(w+2) before multiplying by x. -/
def graph (divideFirst : Bool) (x e : Nat) :=
  let two := 0x4000000000000000
  let w := mul e (add e two)
  let d := add w two
  if divideFirst then mul x (div w d) else div (mul x w) d

set_option exponentiation.threshold 2048 in
/-- The exact Mish value rounds successfully through binary64 here.
The discrepancy is caused by the order of operations. -/
theorem mish_rounding_order :
    rounded binary32 .mish 0xb3a00000 0xb33fffff ∧
    rounded binary64 .mish 0xb3a00000 0xbe67ffffefffffff ∧
    IEEE754.f64ToF32Mode .rn 0xbe67ffffefffffff = 0xb33fffff ∧
    rounded binary64 .exp 0xb3a00000 0x3fefffffd8000019 ∧
    Fused.read binary64 0xbe74000000000000 =
      (Fused.read binary32 0xb3a00000).scale (binary64.q - binary32.q) ∧
    graph false 0xbe74000000000000 0x3fefffffd8000019 = 0xbe67ffffefffffff ∧
    graph true 0xbe74000000000000 0x3fefffffd8000019 = 0xbe67fffff0000000 ∧
    IEEE754.f64ToF32Mode .rn 0xbe67fffff0000000 = 0xb3400000 := by
  refine ⟨certified (by decide +kernel), certified (by decide +kernel), by decide +kernel,
    certified (by decide +kernel), ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rfl

end AsIf.SoftplusCompare
