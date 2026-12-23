import AsIf.MathCore.ErffPoly

/-! The kernel compares the polynomials of `erff` with the Maclaurin series of the error function. -/

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 6000
set_option Elab.async false

/-- Bounds in units of `2^-130`, relative to the argument, and of `2^-128`. -/
def headGap : Nat := 1402883579114094843475736
def segGap : List Nat := [1492850954608477393993194, 730660435181486901222873, 911656893275042875911979,
  452384427932062480106314, 85765204374515509653797, 135945479953506530793041, 23634986917100479977895]

theorem head_ok : headOk headGap = true := by decide +kernel
theorem seg_ok0 : segOk 0 (segGap.getD 0 0) = true := by decide +kernel
theorem seg_ok1 : segOk 1 (segGap.getD 1 0) = true := by decide +kernel
theorem seg_ok2 : segOk 2 (segGap.getD 2 0) = true := by decide +kernel
theorem seg_ok3 : segOk 3 (segGap.getD 3 0) = true := by decide +kernel
theorem seg_ok4 : segOk 4 (segGap.getD 4 0) = true := by decide +kernel
theorem seg_ok5 : segOk 5 (segGap.getD 5 0) = true := by decide +kernel
theorem seg_ok6 : segOk 6 (segGap.getD 6 0) = true := by decide +kernel

theorem seg_ok : ∀ s ≤ 6, segOk s (segGap.getD s 0) = true
  | 0, _ => seg_ok0
  | 1, _ => seg_ok1
  | 2, _ => seg_ok2
  | 3, _ => seg_ok3
  | 4, _ => seg_ok4
  | 5, _ => seg_ok5
  | 6, _ => seg_ok6

theorem seg_length : ∀ s ≤ 6, (segT s).length = 12 := by decide +kernel

/-! The range and the arithmetic error of Horner's scheme. -/

/-- The relative error of a product with a word and with a pair, in units of `2^-48`. -/
def wordErr : Rat := 2+1/2^6
def pairErr : Rat := 6+1/2^3

/-- Bounds in units of `2^-60`. -/
def segErr : List Nat := [15791, 14541, 13055, 12481, 12366, 12353, 12353]

theorem head_reach : (reach (1/4) pairErr headT).1 = true ∧ (reach (1/4) pairErr headT).2.1 ≤ 123/100 ∧
    1 ≤ (reach (1/4) pairErr headT).2.1 ∧ (reach (1/4) pairErr headT).2.2 ≤ 19291/2^60 := by decide +kernel

theorem seg_reach : ∀ s ≤ 6, (reach (1/4) wordErr (segT s)).1 = true ∧
    (reach (1/4) wordErr (segT s)).2.2 ≤ (segErr.getD s 0 : Nat)/2^60 := by decide +kernel

end AsIf.Erf
