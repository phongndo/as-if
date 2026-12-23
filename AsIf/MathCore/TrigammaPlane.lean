import AsIf.MathCore.LgammaLanes
import AsIf.MathCore.TrigammaModel

/-!
The Taylor models for the sweeps of `trigamma (-(m+r)) = C r + D r + S (m+r)` with `C r = 1/r^2 + 1/(1-r)^2`,
`D r = trigamma (1+r) + trigamma (2-r)` and `S a = -trigamma (1+a)`.
-/

namespace AsIf.Trigamma
open Packed Poly Sweep Stirling EFT.Lane
open Lgamma (Gen)

/-- `1/r^2 + 1/(1-r)^2`. -/
noncomputable def poles (P K : Nat) : Gen := fun N H A f => forceNat (N-A) fun T => forceInt (-(H:Int)) fun G =>
  (Nat.ble (2*H) A && Nat.ble (A+2*H) N && Nat.blt A N) &&
  recipF (2^P) K N H A fun _ a => recipF (2^P) K N G T fun _ b => addF a b f

/-- `trigamma (1+r) + trigamma (2-r)`, with `n` steps of the recurrence. -/
noncomputable def bulk (P K n : Nat) : Gen := fun N H A f => forceNat (N+A) fun B => forceNat (2*N-A) fun T => forceInt (-(H:Int)) fun G =>
  (Nat.ble (2*H) B && Nat.ble (2*H) T && Nat.blt A (2*N)) &&
  from1F (2^P) K N H n B ⟨[], 0⟩ fun a => from1F (2^P) K N G n T a f

/-- `-trigamma (1+a)`, with `n` steps. -/
noncomputable def slow (P K n : Nat) : Gen := fun N H A f => forceNat (N+A) fun B =>
  Nat.ble (2*H) B && from1F (2^P) K N H n B ⟨[], 0⟩ fun u => modelAxpyF ⟨[], 0⟩ (-1) u f

/-- `trigamma (-a)` for `0 < a < 1`. -/
noncomputable def below (P K n : Nat) : Gen := fun N H A f =>
  Nat.ble (2*H) A && Nat.blt (A+2*H) N && modelF (2^P) K true N H n A f

/-- `trigamma a` for `0 < a`. -/
noncomputable def above (P K n : Nat) : Gen := fun N H A f => Nat.ble (2*H) A && modelF (2^P) K false N H n A f

/-- The error from the size `v` of the result, in units of `2^-48`: fractions next to an integer have large results. -/
noncomputable def byLoss (q : Nat) : Nat → Nat → Nat → Nat → Nat := fun P _ _ v =>
  cond (Nat.ble v (62*2^P)) (q*v) (cond (Nat.ble v (1000*2^P)) (160*v) (362*v))

end AsIf.Trigamma
