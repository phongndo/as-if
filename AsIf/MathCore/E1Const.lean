import AsIf.Float.Fast32

/-! Convergent 128 of the continued fraction of `e^x*E_1(x)` at `x = 1`, as integers. -/

namespace AsIf.E1
open Program (forceNat)
open EFT.Lane (forceInt)

/-- The factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-- `a*n!`, with every product forced. -/
noncomputable def factN : Nat → Nat → (Nat → Bool) → Bool
  | 0, a, f => f a
  | n+1, a, f => forceNat (Nat.mul a (n+1)) fun a => factN n a f

theorem factN_eq (n a : Nat) (f : Nat → Bool) : factN n a f = f (a*fact n) := by
  induction n generalizing a with
  | zero => rw [factN, fact, Nat.mul_one]
  | succ n ih => rw [factN, Program.forceNat_eq, ih, fact, ← Nat.mul_assoc]; rfl

/-- Numerators `a, b` and denominators `c, d` of two neighbouring convergents, `m` steps further. -/
noncomputable def conv : Nat → Nat → Int → Int → Int → Int → (Int → Int → Bool) → Bool
  | 0, _, _, b, _, d, k => k b d
  | m+1, i, a, b, c, d, k => forceNat (i+1) fun j => forceInt ((2*j+2)*b - j*j*a) fun b' =>
      forceInt ((2*j+2)*d - j*j*c) fun d' => conv m j b b' d d' k

/-- `2^60*G(1)`, rounded down. -/
def g0 : Int := 687541698237981439

theorem conv_ok : conv 127 0 0 1 1 2 (fun b d => factN 128 1 fun f => decide (g0*d ≤ b*((2^60 : Nat) : Int)) &&
    (decide (b*((2^60 : Nat) : Int) ≤ (g0+1)*d) && decide (((f*2^28 : Nat) : Int) ≤ d))) = true := by decide +kernel

end AsIf.E1
