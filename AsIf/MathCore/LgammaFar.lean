import AsIf.MathCore.LgammaModel

/-! The model for large arguments, the margins, and the reference polynomial next to 1. -/

namespace AsIf.Lgamma
open AsIf.Stirling AsIf.Sweep AsIf.EFT.Lane AsIf.Digamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

variable (P K : Nat) (L : Model)

/-- `log (Gamma x)` without the sum of the Stirling series, which is at most `1/(11*x)`. The logarithm is scaled by a power of 2, so that
its reciprocal keeps its digits. -/
noncomputable def farG : Gen := fun N H A f => Nat.ble (4*N) A && Nat.ble (2*H) A && forceNat (Nat.log2 (A/N)) fun s => forceNat (N*2^s) fun B =>
  lnF P K L B H A fun l => modelAxpyF l s L fun l =>
  forceInt ((2*A : Nat) - (N:Int)) fun a => forceInt (2*(H:Int)) fun b => forceNat (2*N) fun d => tiltF a b d 0 l.c fun p =>
  forceNat (l.e*(a.natAbs + b.natAbs)/d + l.c.length + 2) fun e =>
  forceInt (((root*2^P/2^140 : Nat) : Int) - (A:Int)*2^P/(N:Int)) fun c => forceInt (-(H:Int)*2^P/(N:Int)) fun h =>
  addF ⟨p, e⟩ ⟨[c, h], 4⟩ fun p => forceNat (2^P*N/(5*A) + 1) fun e => addF p ⟨[], e⟩ f

/-- The margin for a sum `C + S`: `c*|C| + s*|S| + k`. -/
def byPair (c s k : Nat) : Nat → Nat → Nat → Nat → Nat := fun P q t _ => c*q + s*t + k*2^P

/-- `log (Gamma (1+x))` for `|x| ≤ 1/128`: the coefficients in units of `2^-110`, the last one first. -/
def nearOne : List Int := [108199471103587843598183494057984, (-118065064374352664128172794576896), 129936524696164359385079831592960, (-144520139730455505413003827740672), 162920865697266922834090107338752, (-186987456616286479019691667881984), 220097799366419070426816294158336, (-269201836277924531013141009385472), 351233970394849929987595901808464, (-520119690171305410292614501819865), 1067623248474120534378714967386111, (-749268770891330209180221291392637), 931753]

theorem nearOne_ok : (ratioF (2^135) 2 1 fun L => lgamF 135 26 L 50 7 128 1 128 fun m => polyF 135 110 0 1 128 nearOne ⟨[], 0⟩ fun p =>
    modelAxpyF m (-1) p fun d => Nat.ble d.hi (2^55) && decide (-(2^55) ≤ d.lo)) = true := by decide +kernel

end AsIf.Lgamma
