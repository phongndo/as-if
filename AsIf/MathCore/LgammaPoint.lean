import AsIf.MathCore.LgammaCode
import AsIf.MathCore.LgammaModel
import AsIf.MathCore.DigammaPoint

/-! The check of one input: the code runs in the kernel, and a constant model of the function shows that the result is right. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling AsIf.BesselJ.Run
open AsIf.Digamma (lands codeIs word Marks withLog)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

variable (P : Nat) (L : Model)

variable (n : Nat)

/-- The steps of the recurrence at `A/2^149`. -/
noncomputable def steps (A : Nat) : Nat := cond (Nat.blt A (2^155)) n 0

/-- The number `p/2^149` is the rounded value of `log (Gamma x)`, for `x > 0`. -/
noncomputable def posTest (x : W) (p : Int) : Bool := forceNat (val x).toNat fun A => Nat.blt 0 A && forceNat (steps n A) fun n =>
  posG P 1 L n 7 (2^149) 0 A fun a => lands P p a

/-- The same for `log |Gamma x|` with `x < 0`. -/
noncomputable def negTest (x : W) (p : Int) : Bool := forceNat (-val x).toNat fun A => Nat.blt 0 A && forceNat (A % 2^149) fun R =>
  Nat.blt 0 R && poleG P 1 L (2^149) 0 R fun a => ringG P 1 L n 7 (2^149) 0 R fun b => forceNat (steps n A) fun n =>
    leftG P 1 L n 7 (2^149) 0 A fun c => addF a b fun a => addF a c fun a => lands P p a

/-- The run of the code below 0. -/
noncomputable def downK (x : W) (k : Int → Bool) : Bool := cond (Nat.blt (x.toNat - 2^31) 0x3f000000) (nearK x k) (leftK x k)

/-- The code has the listed results. The input number of `(y, w, k)` is `y - o`. -/
noncomputable def codes (neg : Bool) (b o : Nat) (cuts : Marks) : Bool := cuts.all fun ex => ex.2.all fun h =>
  forceWord (word neg b (h.1 - o)) fun x => cond neg (downK x (codeIs h.2.1)) (upK x (codeIs h.2.1))

/-- The inputs 1 and 2. -/
noncomputable def isRoot (x : W) : Bool := Nat.beq x.toNat 0x3f800000 || Nat.beq x.toNat 0x40000000

/-- Input numbers in the table, or with a check of the code against the constant model. -/
noncomputable def hardAll (neg : Bool) (b o : Nat) (l : List Nat) : Bool := withLog 120 fun L => l.all fun y =>
  forceWord (word neg b (y - o)) fun x => isHard x || isRoot x ||
    cond neg (downK x fun p => negTest 120 L n x p) (upK x fun p => posTest 120 L n x p)

/-! ### The table -/

theorem lookup_hit : ∀ l ∈ ASIF_HARD_LGAMMA, as_if_lgammaf_cr (at1 l 0#32) = at1 l 1#32 := by decide +kernel

end AsIf.Lgamma
