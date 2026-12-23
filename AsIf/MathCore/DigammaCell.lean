import AsIf.MathCore.DigammaModel

/-! The packed powers for blocks of `2^l` lanes, and the bounds of the error of `as_if_digammaf_cr`. -/

namespace AsIf.Digamma
open Packed Poly Sweep Stirling EFT.Lane
open Cell (forceInts forceInts_eq spec double double_eq)

variable {α : Type}

/-! The packed powers for all block lengths, the longest first. -/

def specs (w d : Nat) : Nat → List (List Nat)
  | 0 => [spec w 1 0 d]
  | k+1 => spec w (2^(k+1)) 0 d :: specs w d k

noncomputable def specsF (w d : Nat) : Nat → (List (List Nat) → α) → α
  | 0, f => f [spec w 1 0 d]
  | k+1, f => specsF w d k fun T => forceNat (2^k) fun n => forceNat (2^(w*n)) fun b =>
    double n b (T.headD []) [1] (T.headD []) fun S => f (S::T)

theorem specs_head (w d k : Nat) : (specs w d k).headD [] = spec w (2^k) 0 d := by cases k <;> rfl

theorem specsF_eq (w d k : Nat) (f : List (List Nat) → α) : specsF w d k f = f (specs w d k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [specsF, ih, forceNat_eq, specs_head]
    rw [double_eq (m := 0) (by simp [valueN]) rfl (by omega), ← Nat.pow_succ']
    rfl

theorem specs_get (w d : Nat) {k l : Nat} (h : l ≤ k) : (specs w d k).getD (k-l) [] = spec w (2^l) 0 d := by
  induction k with
  | zero => obtain rfl : l = 0 := by omega
            rfl
  | succ k ih =>
    by_cases c : l = k+1
    · subst c; rw [Nat.sub_self]; rfl
    · rw [show k+1-l = (k-l)+1 by omega, specs, List.getD_cons_succ]; exact ih (by omega)

/-! The bounds of the error. The input is `±(2^23+i)*2^E/2^23` for `E = b-64`. -/

/-- The magnitude of the input `i` of a binade is `(2^23+i)*unitS b/unitN b`. -/
def unitS (b : Nat) : Nat := 2^(b-64)
def unitN (b : Nat) : Nat := 2^(23+(64-b))

/-- The error of the part `π*cot (π*r)` of size `c`, in units of `2^-48`. -/
noncomputable def weigh (P c : Nat) : Nat := bif Nat.ble c (20*2^P) then (bif Nat.ble (114*c) (11*2^P) then 218*c else 104*c + 11*2^P)
  else 220*c

/-- `log 2`. -/
noncomputable def withLog (P : Nat) (f : Model → Bool) : Bool := ratioF (2^P) 2 1 f

end AsIf.Digamma
